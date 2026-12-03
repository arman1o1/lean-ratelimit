import RateLimit.Types

/-!
# RateLimit.TokenBucket

Formally verified discrete-time Token Bucket rate limiter.

Key machine-checked guarantees (0 `sorry`):
- Capacity bound (`tokens ≤ capacity`) is preserved across every `refill` and `allow`.
- Zero-time refill is an identity on valid buckets.
- Exact token conservation per request (`acceptedCost + nextTokens = refilledTokens`).
- Global trace throughput upper bound: over any monotone request trace in `[t₀, tEnd]`,
  total accepted cost is at most `capacity + (tEnd - t₀) * refillRate`.
-/

namespace RateLimit

/-- Discrete-time Token Bucket state. -/
structure TokenBucket where
  /-- Maximum burst capacity (tokens). -/
  capacity : Nat
  /-- Tokens added per unit of elapsed time. -/
  refillRate : Nat
  /-- Current available tokens. -/
  tokens : Nat
  /-- Timestamp of the most recent refill or request. -/
  lastUpdate : Nat
  deriving DecidableEq, Repr

namespace TokenBucket

/-- Invariant: available tokens never exceed bucket capacity. -/
def Valid (b : TokenBucket) : Prop :=
  b.tokens ≤ b.capacity

/-- Create a full token bucket at timestamp `startTime`. -/
def init (capacity refillRate startTime : Nat) : TokenBucket :=
  { capacity, refillRate, tokens := capacity, lastUpdate := startTime }

/-- Advance the bucket clock to `now` (clamped monotonically) and replenish tokens up to capacity. -/
def refill (b : TokenBucket) (now : Nat) : TokenBucket :=
  let dt := now - b.lastUpdate
  let added := dt * b.refillRate
  { b with
    tokens := min b.capacity (b.tokens + added)
    lastUpdate := max b.lastUpdate now }

/-- Evaluate a request of weight `cost` at timestamp `now`. -/
def allow (b : TokenBucket) (now cost : Nat) : Decision × TokenBucket :=
  let b' := b.refill now
  if cost ≤ b'.tokens then
    (.allowed, { b' with tokens := b'.tokens - cost })
  else
    (.rejected, b')

/-- Cost actually consumed by a decision. -/
def acceptedCost (d : Decision) (cost : Nat) : Nat :=
  match d with
  | .allowed => cost
  | .rejected => 0

/-- Run a sequence of `(timestamp, cost)` requests and return `(totalAcceptedCost, finalBucket)`. -/
def runTrace (b : TokenBucket) : List (Nat × Nat) → Nat × TokenBucket
  | [] => (0, b)
  | (now, cost) :: rest =>
    let (dec, b1) := b.allow now cost
    let (accRest, bFinal) := b1.runTrace rest
    (acceptedCost dec cost + accRest, bFinal)

/-- Predicate stating that all request timestamps are non-decreasing within `[tStart, tEnd]`. -/
def MonotoneTrace (tStart tEnd : Nat) : List (Nat × Nat) → Prop
  | [] => tStart ≤ tEnd
  | (now, _) :: rest => tStart ≤ now ∧ MonotoneTrace now tEnd rest

theorem init_valid (capacity refillRate startTime : Nat) :
    (init capacity refillRate startTime).Valid := by
  simp [init, Valid]

theorem refill_valid (b : TokenBucket) (now : Nat) :
    (b.refill now).Valid := by
  simp only [refill, Valid]
  omega

theorem refill_zero_dt (b : TokenBucket) (h : b.Valid) :
    b.refill b.lastUpdate = b := by
  cases b with
  | mk cap rate toks last =>
    simp only [Valid] at h
    simp only [refill, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    congr 1 <;> omega

theorem refill_time_monotone (b : TokenBucket) (now : Nat) :
    b.lastUpdate ≤ (b.refill now).lastUpdate := by
  simp only [refill]
  omega

theorem refill_tokens_ge (b : TokenBucket) (now : Nat) (h : b.Valid) :
    b.tokens ≤ (b.refill now).tokens := by
  simp only [Valid] at h
  simp only [refill]
  omega

theorem allow_preserves_valid (b : TokenBucket) (now cost : Nat) :
    (b.allow now cost).2.Valid := by
  simp only [allow]
  split
  · simp only [Valid, refill]
    omega
  · exact refill_valid b now

theorem allow_preserves_config (b : TokenBucket) (now cost : Nat) :
    (b.allow now cost).2.capacity = b.capacity ∧
    (b.allow now cost).2.refillRate = b.refillRate := by
  simp only [allow]
  split <;> simp [refill]

theorem allow_zero_cost (b : TokenBucket) (now : Nat) :
    (b.allow now 0).1 = .allowed := by
  simp [allow]

theorem allow_exceeds_capacity_rejected (b : TokenBucket) (now cost : Nat)
    (h : b.capacity < cost) :
    (b.allow now cost).1 = .rejected := by
  simp only [allow]
  have hle : (b.refill now).tokens ≤ b.capacity := refill_valid b now
  have hnot : ¬ cost ≤ (b.refill now).tokens := by omega
  simp [hnot]

theorem allow_accounting (b : TokenBucket) (now cost : Nat) :
    acceptedCost (b.allow now cost).1 cost + (b.allow now cost).2.tokens =
      (b.refill now).tokens := by
  simp only [allow]
  split <;> simp [acceptedCost] <;> omega

theorem allow_throughput_step (b : TokenBucket) (now cost : Nat) :
    acceptedCost (b.allow now cost).1 cost + (b.allow now cost).2.tokens ≤
      b.tokens + (now - b.lastUpdate) * b.refillRate := by
  rw [allow_accounting]
  simp only [refill]
  omega

theorem runTrace_throughput_invariant (b : TokenBucket) (reqs : List (Nat × Nat)) (tEnd : Nat)
    (hMono : MonotoneTrace b.lastUpdate tEnd reqs) :
    (b.runTrace reqs).1 + (b.runTrace reqs).2.tokens ≤
      b.tokens + (tEnd - b.lastUpdate) * b.refillRate := by
  induction reqs generalizing b with
  | nil =>
    simp [runTrace]
  | cons hd tl ih =>
    rcases hd with ⟨now, cost⟩
    rcases hMono with ⟨hle, htl⟩
    simp only [runTrace]
    have hstep := allow_throughput_step b now cost
    have hcfg := allow_preserves_config b now cost
    have hlast : (b.allow now cost).2.lastUpdate = now := by
      simp only [allow]
      split <;> simp only [refill] <;> omega
    have htl' : MonotoneTrace (b.allow now cost).2.lastUpdate tEnd tl := by
      rw [hlast]
      exact htl
    have hih := ih (b.allow now cost).2 htl'
    rw [hlast, hcfg.2] at hih
    have hEnd : now ≤ tEnd := by
      have aux : ∀ t1 t2 l, MonotoneTrace t1 t2 l → t1 ≤ t2 := by
        intro t1 t2 l
        induction l generalizing t1 with
        | nil => intro hm; exact hm
        | cons p ps ihp =>
          intro hm
          exact Nat.le_trans hm.1 (ihp p.1 hm.2)
      exact aux now tEnd tl htl
    have hsplit : (now - b.lastUpdate) * b.refillRate + (tEnd - now) * b.refillRate =
        (tEnd - b.lastUpdate) * b.refillRate := by
      rw [← Nat.add_mul]
      have hsub : (now - b.lastUpdate) + (tEnd - now) = tEnd - b.lastUpdate := by omega
      rw [hsub]
    omega

/-- Global safety theorem: total accepted cost across any monotone trace in `[b.lastUpdate, tEnd]`
    never exceeds `b.capacity + (tEnd - b.lastUpdate) * b.refillRate`. -/
theorem runTrace_throughput_bound (b : TokenBucket) (hValid : b.Valid)
    (reqs : List (Nat × Nat)) (tEnd : Nat)
    (hMono : MonotoneTrace b.lastUpdate tEnd reqs) :
    (b.runTrace reqs).1 ≤ b.capacity + (tEnd - b.lastUpdate) * b.refillRate := by
  have hinv := runTrace_throughput_invariant b reqs tEnd hMono
  simp only [Valid] at hValid
  omega

end TokenBucket

end RateLimit
