import RateLimit

open RateLimit

-- Compile-time axiom audit: ensure key theorems use zero sorryAx or compiler axioms
#print axioms TokenBucket.runTrace_throughput_bound
#print axioms TokenBucket.allow_accounting
#print axioms LeakyBucket.allow_preserves_valid
#print axioms FixedWindow.allow_window_cap

private def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL [{label}]: expected {repr expected}, got {repr actual}"

def main : IO UInt32 := do
  -- 1. TokenBucket burst & refill recovery
  let tb0 := TokenBucket.init 10 2 0
  let (d1, tb1) := tb0.allow 0 6
  assertEq "tb_burst_allow" d1 Decision.allowed
  assertEq "tb_tokens_after_burst" tb1.tokens 4

  let (d2, tb2) := tb1.allow 0 5
  assertEq "tb_overdraw_reject" d2 Decision.rejected
  assertEq "tb_tokens_unchanged_on_reject" tb2.tokens 4

  let (d3, tb3) := tb2.allow 3 8
  assertEq "tb_refill_allow" d3 Decision.allowed
  assertEq "tb_tokens_after_refill_consume" tb3.tokens 2

  -- Out-of-order (past) timestamp does not move clock backward or add tokens
  let (d4, tb4) := tb3.allow 1 3
  assertEq "tb_past_ts_reject" d4 Decision.rejected
  assertEq "tb_past_ts_clock_monotone" tb4.lastUpdate 3

  -- Trace total accepted cost
  let (totalAcc, tbEnd) := tb0.runTrace [(0, 6), (0, 5), (3, 8), (5, 4)]
  assertEq "tb_trace_total" totalAcc 18
  assertEq "tb_trace_final_tokens" tbEnd.tokens 2

  -- 2. LeakyBucket queueing & draining
  let lb0 := LeakyBucket.init 5 1 0
  let (ld1, lb1) := lb0.allow 0 4
  assertEq "lb_allow_initial" ld1 Decision.allowed
  assertEq "lb_level_initial" lb1.level 4

  let (ld2, lb2) := lb1.allow 0 2
  assertEq "lb_reject_overflow" ld2 Decision.rejected
  assertEq "lb_level_unchanged" lb2.level 4

  let (ld3, lb3) := lb2.allow 3 3
  assertEq "lb_allow_after_drain" ld3 Decision.allowed
  assertEq "lb_level_after_drain" lb3.level 4

  -- 3. FixedWindow capping & window rollover
  let fw0 := FixedWindow.init 5 10 0
  let (fd1, fw1) := fw0.allow 2 3
  assertEq "fw_allow_1" fd1 Decision.allowed
  assertEq "fw_count_1" fw1.count 3

  let (fd2, fw2) := fw1.allow 7 3
  assertEq "fw_reject_cap" fd2 Decision.rejected
  assertEq "fw_count_unchanged" fw2.count 3

  let (fd3, fw3) := fw2.allow 10 5
  assertEq "fw_rollover_allow" fd3 Decision.allowed
  assertEq "fw_rollover_start" fw3.windowStart 10
  assertEq "fw_rollover_count" fw3.count 5

  IO.println "All 19 lean-ratelimit assertions passed!"
  return 0
