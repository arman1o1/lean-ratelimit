import RateLimit.Types

/-!
# RateLimit.LeakyBucket

Formally verified discrete-time Leaky Bucket (queue-drain) rate limiter.

Key machine-checked guarantees (0 `sorry`):
- Queue level never exceeds `capacity` across every `drain` and `allow`.
- Zero-time drain is an exact identity.
- Draining monotonically reduces or preserves queue level.
- Exact queue accounting on every admission decision.
-/

namespace RateLimit

/-- Discrete-time Leaky Bucket state. -/
structure LeakyBucket where
  /-- Maximum queue depth. -/
  capacity : Nat
  /-- Units drained per unit of elapsed time. -/
  leakRate : Nat
  /-- Current queued level. -/
  level : Nat
  /-- Timestamp of the most recent drain or request. -/
  lastUpdate : Nat
  deriving DecidableEq, Repr

namespace LeakyBucket

/-- Invariant: current queue level never exceeds capacity. -/
def Valid (b : LeakyBucket) : Prop :=
  b.level ≤ b.capacity

/-- Create an empty leaky bucket at timestamp `startTime`. -/
def init (capacity leakRate startTime : Nat) : LeakyBucket :=
  { capacity, leakRate, level := 0, lastUpdate := startTime }

/-- Drain queued work based on elapsed time since `lastUpdate`. -/
def drain (b : LeakyBucket) (now : Nat) : LeakyBucket :=
  let dt := now - b.lastUpdate
  let leaked := dt * b.leakRate
  { b with
    level := b.level - leaked
    lastUpdate := max b.lastUpdate now }

/-- Evaluate a request of weight `cost` at timestamp `now`. -/
def allow (b : LeakyBucket) (now cost : Nat) : Decision × LeakyBucket :=
  let b' := b.drain now
  if b'.level + cost ≤ b'.capacity then
    (.allowed, { b' with level := b'.level + cost })
  else
    (.rejected, b')

theorem init_valid (capacity leakRate startTime : Nat) :
    (init capacity leakRate startTime).Valid := by
  simp [init, Valid]

theorem drain_valid (b : LeakyBucket) (now : Nat) (h : b.Valid) :
    (b.drain now).Valid := by
  simp only [Valid] at h ⊢
  simp only [drain]
  omega

theorem drain_zero_dt (b : LeakyBucket) :
    b.drain b.lastUpdate = b := by
  cases b with
  | mk cap rate lvl last =>
    simp only [drain, Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
    congr 1
    omega

theorem drain_level_le (b : LeakyBucket) (now : Nat) :
    (b.drain now).level ≤ b.level := by
  simp only [drain]
  omega

theorem allow_preserves_valid (b : LeakyBucket) (now cost : Nat) (h : b.Valid) :
    (b.allow now cost).2.Valid := by
  simp only [allow]
  split
  · simp only [Valid]
    assumption
  · exact drain_valid b now h

theorem allow_exceeds_capacity_rejected (b : LeakyBucket) (now cost : Nat)
    (h : b.capacity < cost) :
    (b.allow now cost).1 = .rejected := by
  simp only [allow]
  have hnot : ¬ (b.drain now).level + cost ≤ (b.drain now).capacity := by
    simp only [drain]
    omega
  simp [hnot]

theorem allow_conservation (b : LeakyBucket) (now cost : Nat) :
    (b.allow now cost).2.level =
      (b.drain now).level + (if (b.allow now cost).1 = .allowed then cost else 0) := by
  simp only [allow]
  split <;> simp

end LeakyBucket

end RateLimit
