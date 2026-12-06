import DoctoralMarkerSpec

set_option autoImplicit false
namespace Panini.Project3.AllMarkers

/-- Keep the first 42 sounds and all fourteen terminal boundaries, and choose
the final sound freely. The two fixed prefixes encode their own readings. -/
def finalVariant (base : Layout) (last : Sound) : Layout :=
  ⟨base.word.take 42 ++ [last], base.finish⟩

def eligibleFinals : List Sound := Edition.soundTypes.filter (fun x => 10 ≤ soundId x)

def FinalClaim : Prop :=
  eligibleFinals.Nodup ∧ eligibleFinals.length = 32 ∧
  (∀ x, x ∈ eligibleFinals ↔ Edition.editorial .haL x ∧ x ≠ .h) ∧
  (∀ x, Fits (finalVariant wordSource x) sourceName Edition.editorial damaged ↔ x ∈ eligibleFinals) ∧
  (∀ x, Fits (finalVariant wordFigure x) figureName Edition.printed damaged ↔ x ∈ eligibleFinals)

end Panini.Project3.AllMarkers
