/-!
# RateLimit.Types

Shared decision types for formally verified rate limiters.
-/

namespace RateLimit

/-- Outcome of evaluating a single incoming request against a rate limiter. -/
inductive Decision where
  | allowed
  | rejected
  deriving DecidableEq, Repr, BEq

namespace Decision

/-- Returns `true` when the request was accepted. -/
def isAllowed : Decision → Bool
  | .allowed => true
  | .rejected => false

instance : ToString Decision where
  toString
    | .allowed => "ALLOW"
    | .rejected => "REJECT"

end Decision

end RateLimit
