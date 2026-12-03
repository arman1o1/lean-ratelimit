import RateLimit

open RateLimit

private def parseEvent (s : String) : Option (Nat × Nat) :=
  match s.splitOn ":" with
  | [tStr, cStr] =>
    match tStr.toNat?, cStr.toNat? with
    | some t, some c => some (t, c)
    | _, _ => none
  | _ => none

private def parseEvents (args : List String) : Except String (List (Nat × Nat)) :=
  args.mapM fun s =>
    match parseEvent s with
    | some ev => pure ev
    | none => throw s!"Invalid event '{s}'. Expected format <time>:<cost> (e.g. 10:2)."

private def runDemo : IO Unit := do
  IO.println "=== TokenBucket Demo (capacity=5, refillRate=1, startTime=0) ==="
  let mut tb := TokenBucket.init 5 1 0
  for (t, cost) in [(0, 3), (0, 3), (2, 3), (5, 4)] do
    let (dec, tb') := tb.allow t cost
    tb := tb'
    IO.println s!"  t={t} cost={cost} -> {dec} (tokens={tb.tokens}/{tb.capacity})"

  IO.println "=== LeakyBucket Demo (capacity=4, leakRate=1, startTime=0) ==="
  let mut lb := LeakyBucket.init 4 1 0
  for (t, cost) in [(0, 3), (0, 2), (2, 2)] do
    let (dec, lb') := lb.allow t cost
    lb := lb'
    IO.println s!"  t={t} cost={cost} -> {dec} (level={lb.level}/{lb.capacity})"

  IO.println "=== FixedWindow Demo (limit=4, windowSize=10, startTime=0) ==="
  let mut fw := FixedWindow.init 4 10 0
  for (t, cost) in [(1, 2), (5, 2), (8, 1), (10, 3)] do
    let (dec, fw') := fw.allow t cost
    fw := fw'
    IO.println s!"  t={t} cost={cost} -> {dec} (count={fw.count}/{fw.limit}, windowStart={fw.windowStart})"

private def usage : String :=
  "Usage:\n" ++
  "  lean-ratelimit demo\n" ++
  "  lean-ratelimit token-bucket <capacity> <refillRate> <t:cost>...\n" ++
  "  lean-ratelimit leaky-bucket <capacity> <leakRate> <t:cost>...\n" ++
  "  lean-ratelimit fixed-window <limit> <windowSize> <t:cost>..."

def main (args : List String) : IO UInt32 := do
  match args with
  | ["demo"] =>
    runDemo
    return 0
  | "token-bucket" :: capStr :: rateStr :: evArgs =>
    match capStr.toNat?, rateStr.toNat?, parseEvents evArgs with
    | some cap, some rate, .ok evs =>
      let mut tb := TokenBucket.init cap rate 0
      for (t, c) in evs do
        let (dec, tb') := tb.allow t c
        tb := tb'
        IO.println s!"t={t} cost={c} -> {dec} (tokens={tb.tokens}/{tb.capacity})"
      return 0
    | _, _, .error err =>
      IO.eprintln err
      return 1
    | _, _, _ =>
      IO.eprintln "Error: capacity and refillRate must be natural numbers."
      return 1
  | "leaky-bucket" :: capStr :: rateStr :: evArgs =>
    match capStr.toNat?, rateStr.toNat?, parseEvents evArgs with
    | some cap, some rate, .ok evs =>
      let mut lb := LeakyBucket.init cap rate 0
      for (t, c) in evs do
        let (dec, lb') := lb.allow t c
        lb := lb'
        IO.println s!"t={t} cost={c} -> {dec} (level={lb.level}/{lb.capacity})"
      return 0
    | _, _, .error err =>
      IO.eprintln err
      return 1
    | _, _, _ =>
      IO.eprintln "Error: capacity and leakRate must be natural numbers."
      return 1
  | "fixed-window" :: limStr :: winStr :: evArgs =>
    match limStr.toNat?, winStr.toNat?, parseEvents evArgs with
    | some lim, some win, .ok evs =>
      if win == 0 then
        IO.eprintln "Error: windowSize must be greater than 0."
        return 1
      let mut fw := FixedWindow.init lim win 0
      for (t, c) in evs do
        let (dec, fw') := fw.allow t c
        fw := fw'
        IO.println s!"t={t} cost={c} -> {dec} (count={fw.count}/{fw.limit}, windowStart={fw.windowStart})"
      return 0
    | _, _, .error err =>
      IO.eprintln err
      return 1
    | _, _, _ =>
      IO.eprintln "Error: limit and windowSize must be natural numbers."
      return 1
  | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | _ =>
    IO.eprintln usage
    return 1
