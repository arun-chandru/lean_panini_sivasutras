import DoctoralMarkerSpec

/-! Unique optimal omissions with all fourteen labelled ends. The quantifiers
range over layouts of arbitrary length and allow repetitions of non-h sounds.
An omission list is allowed to contain repeated keys. -/
set_option autoImplicit false
namespace Panini.Project3.AllMarkers

def QuartetClaim (witness : Layout) (names : Key → Spelling) (rows : Matrix) : Prop :=
  Fits witness names rows damaged ∧
  ∀ omissions : List Key, omissions.length ≤ 4 →
    ((∃ layout : Layout, Fits layout names rows omissions) ↔
      omissions.length = 4 ∧ ∀ k : Key, k ∈ omissions ↔ k ∈ damaged)

end Panini.Project3.AllMarkers
