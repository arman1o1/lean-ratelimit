import RateLimit.Types

/-!
# RateLimit.FixedWindow

Formally verified Fixed-Window counter rate limiter.

Key machine-checked guarantees (0 `sorry`):
- Window count never exceeds `limit` across every `advance` and `allow`.
- Crossing into a new window always resets `count` to `0`.
- Requests exceeding `limit` are always rejected.
-/

namespace RateLimit

/-- Fixed-Window counter state. -/
structure FixedWindow where
  /-- Maximum total request weight allowed per window. -/
  limit : Nat
  /-- Duration of each fixed window (must be positive for validity). -/
  windowSize : Nat
  /-- Start timestamp of the active window. -/
  windowStart : Nat
  /-- Accumulated request weight in the active window. -/
  count : Nat
  deriving DecidableEq, Repr

namespace FixedWindow

/-- Invariant: count does not exceed limit and window duration is positive. -/
def Valid (w : FixedWindow) : Prop :=
  w.count ≤ w.limit ∧ 0 < w.windowSize

/-- Create a fresh fixed window starting at `startTime`. -/
def init (limit windowSize startTime : Nat) : FixedWindow :=
  { limit, windowSize, windowStart := startTime, count := 0 }

/-- Roll over the window counter if `now` has moved past the active window. -/
def advance (w : FixedWindow) (now : Nat) : FixedWindow :=
  if w.windowSize > 0 ∧ w.windowStart + w.windowSize ≤ now then
    let elapsedWindows := (now - w.windowStart) / w.windowSize
    { w with
      windowStart := w.windowStart + elapsedWindows * w.windowSize
      count := 0 }
  else
    w

/-- Evaluate a request of weight `cost` at timestamp `now`. -/
def allow (w : FixedWindow) (now cost : Nat) : Decision × FixedWindow :=
  let w' := w.advance now
  if w'.count + cost ≤ w'.limit then
    (.allowed, { w' with count := w'.count + cost })
  else
    (.rejected, w')

theorem init_valid (limit windowSize startTime : Nat) (hPos : 0 < windowSize) :
    (init limit windowSize startTime).Valid := by
  simp [init, Valid, hPos]

theorem advance_valid (w : FixedWindow) (now : Nat) (h : w.Valid) :
    (w.advance now).Valid := by
  simp only [advance]
  split
  · exact ⟨Nat.zero_le _, h.2⟩
  · exact h

theorem advance_resets_on_new_window (w : FixedWindow) (now : Nat)
    (hPos : 0 < w.windowSize) (hPast : w.windowStart + w.windowSize ≤ now) :
    (w.advance now).count = 0 := by
  simp only [advance]
  have hcond : w.windowSize > 0 ∧ w.windowStart + w.windowSize ≤ now := ⟨hPos, hPast⟩
  simp [hcond]

theorem allow_preserves_valid (w : FixedWindow) (now cost : Nat) (h : w.Valid) :
    (w.allow now cost).2.Valid := by
  have hv := advance_valid w now h
  simp only [allow]
  split
  · exact ⟨by assumption, hv.2⟩
  · exact hv

theorem allow_exceeds_limit_rejected (w : FixedWindow) (now cost : Nat)
    (h : w.limit < cost) :
    (w.allow now cost).1 = .rejected := by
  simp only [allow]
  have hlim : (w.advance now).limit = w.limit := by
    simp only [advance]
    split <;> rfl
  have hnot : ¬ (w.advance now).count + cost ≤ (w.advance now).limit := by
    omega
  simp [hnot]

theorem allow_window_cap (w : FixedWindow) (now cost : Nat) (h : w.Valid) :
    (w.allow now cost).2.count ≤ w.limit := by
  have hv := allow_preserves_valid w now cost h
  have hlim : (w.allow now cost).2.limit = w.limit := by
    simp only [allow]
    split <;> (simp only [advance]; split <;> rfl)
  rw [← hlim]
  exact hv.1

end FixedWindow

end RateLimit
