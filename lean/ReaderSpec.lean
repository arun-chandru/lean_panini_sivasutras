import DoctoralQuartetSpec

/-! Reader's independent formulation of the central question. This file imports
the specification and introduces propositions, without importing a solution.
ReaderChecks.lean later asks Lean to apply the released proofs to these types. -/
set_option autoImplicit false
namespace Panini.Project3.ReaderSpec
open AllMarkers

def TargetKeys : List Key := [.jhaL, .shaL, .raL, .vaL]

def CentralQuestion (w : Layout) (n : Key → Spelling) (m : Matrix) : Prop :=
  Fits w n m TargetKeys ∧
  ∀ omissions : List Key, omissions.length ≤ 4 →
    ((∃ l : Layout, Fits l n m omissions) ↔
     omissions.length = 4 ∧ ∀ k : Key, k ∈ omissions ↔ k ∈ TargetKeys)

end Panini.Project3.ReaderSpec
