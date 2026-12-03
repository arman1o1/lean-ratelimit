# lean-ratelimit

Formally verified, zero-dependency rate limiters (**Token Bucket**, **Leaky Bucket**, and **Fixed Window**) written in pure Lean 4 (`v4.36.0`).

## Why lean-ratelimit?

Rate limiters sit on the hot path of API gateways, distributed services, and LLM inference routers, where subtle off-by-one, burst-overflow, clock-regression, or window-rollover bugs lead to outages or runaway billing.

**`lean-ratelimit`** implements three classic discrete-time rate limiters in pure Lean 4 with **zero external dependencies** (no Mathlib required, builds in seconds) and ships machine-checked proofs (0 `sorry`) of their core safety invariants alongside a runnable `lake exe` simulation CLI.

## Verified Theorems

All theorems are kernel-verified with zero `sorry` and zero compiler-trust axioms:

| Module | Theorem | Guarantee |
| :--- | :--- | :--- |
| `RateLimit.TokenBucket` | `init_valid`, `refill_valid`, `allow_preserves_valid` | `tokens ≤ capacity` holds across initialization, refill, and every request |
| `RateLimit.TokenBucket` | `refill_zero_dt` | Zero elapsed time leaves a valid bucket unchanged |
| `RateLimit.TokenBucket` | `refill_time_monotone` | Out-of-order timestamps never move `lastUpdate` backward |
| `RateLimit.TokenBucket` | `allow_accounting` | Exact token conservation: `acceptedCost + nextTokens = refilledTokens` |
| `RateLimit.TokenBucket` | `allow_exceeds_capacity_rejected` | Requests exceeding `capacity` are always rejected |
| `RateLimit.TokenBucket` | `runTrace_throughput_bound` | Over any monotone trace in `[t₀, tEnd]`, total accepted cost `≤ capacity + (tEnd - t₀) * refillRate` |
| `RateLimit.LeakyBucket` | `init_valid`, `drain_valid`, `allow_preserves_valid` | Queue `level ≤ capacity` holds across all transitions |
| `RateLimit.LeakyBucket` | `drain_zero_dt`, `drain_level_le` | Zero-time drain is an identity; draining never increases queue depth |
| `RateLimit.LeakyBucket` | `allow_conservation` | Exact queue accounting on every admission decision |
| `RateLimit.FixedWindow` | `init_valid`, `advance_valid`, `allow_preserves_valid` | `count ≤ limit` and `0 < windowSize` hold across all transitions |
| `RateLimit.FixedWindow` | `advance_resets_on_new_window` | Crossing into a new window always resets `count` to `0` |
| `RateLimit.FixedWindow` | `allow_window_cap` | No request can push a window's count above `limit` |

## Quickstart

Requires Lean 4 (`elan` / `lake`, pinned in `lean-toolchain` to `leanprover/lean4:v4.36.0`).

### Build and Test

```bash
git clone https://github.com/arman1o1/lean-ratelimit.git
cd lean-ratelimit
lake build
lake exe lean-ratelimit-tests
```

### Use as a Lake Dependency

Add `lean-ratelimit` to your `lakefile.toml`:

```toml
[[require]]
name = "lean-ratelimit"
git = "https://github.com/arman1o1/lean-ratelimit.git"
rev = "main"
```

Then import it in Lean 4:

```lean
import RateLimit

open RateLimit

#eval
  let tb := TokenBucket.init 10 2 0
  let (d1, tb1) := tb.allow 0 6
  let (d2, _) := tb1.allow 3 8
  (d1, d2)
```

### CLI Simulation

Run the built-in demo or simulate custom `<time>:<cost>` traces:

```bash
lake exe lean-ratelimit demo
lake exe lean-ratelimit token-bucket 10 2 0:6 0:5 3:8 5:4
lake exe lean-ratelimit leaky-bucket 5 1 0:4 0:2 3:3
lake exe lean-ratelimit fixed-window 5 10 2:3 7:3 10:5
```

## Architecture

- `RateLimit/Types.lean` — Shared `Decision` (`allowed` / `rejected`) type and string formatting.
- `RateLimit/TokenBucket.lean` — Token Bucket state machine, trace evaluator, and global throughput-bound proof.
- `RateLimit/LeakyBucket.lean` — Leaky Bucket queue-drain state machine and conservation proofs.
- `RateLimit/FixedWindow.lean` — Fixed-Window counter state machine and rollover/cap proofs.
- `Main.lean` — Command-line simulator (`lean-ratelimit`).
- `Tests/Main.lean` — Compile-time `#print axioms` audit + runtime assertion suite (`lean-ratelimit-tests`).

## License

MIT License — see [LICENSE](LICENSE).
