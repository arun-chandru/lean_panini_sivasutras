import DoctoralAddressCore
import DoctoralMarker

set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.AllMarkers

/-- Two exact intervals with the same terminal boundary have nested memberships. -/
private theorem nestedEnd {w : List Sound} {end_ : Nat} {firstSound secondSound : Sound} {p q : Sound → Prop}
    (left : EndsAt w firstSound p end_) (right : EndsAt w secondSound q end_) :
    (∀ x, p x → q x) ∨ (∀ x, q x → p x) := by
  obtain ⟨i, _, _, _, first⟩ := left
  obtain ⟨j, _, _, _, second⟩ := right
  by_cases earlier : i ≤ j
  · right
    intro x hx
    obtain ⟨pos, lo, hi, eq⟩ := (second x).mp hx
    exact (first x).mpr ⟨pos, by omega, hi, eq⟩
  · left
    intro x hx
    obtain ⟨pos, lo, hi, eq⟩ := (first x).mp hx
    exact (second x).mpr ⟨pos, by omega, hi, eq⟩

theorem mixed : MixedMinimumClaim := by
  refine ⟨?_,mixedSourceWitness⟩
  intro l xs fit
  have lost : Key.row28 ∈ xs ∨ Key.jhaRetroS ∈ xs := by
    by_cases one : Key.row28 ∈ xs
    · exact Or.inl one
    by_cases two : Key.jhaRetroS ∈ xs
    · exact Or.inr two
    have x := (fit.2.2.2 _ one).toEndsAt
    have y := (fit.2.2.2 _ two).toEndsAt
    rcases nestedEnd x y with sub | sub
    · exact False.elim ((by decide : ¬ Edition.printed .jhaRetroS .b) (sub .b (by decide)))
    · exact False.elim ((by decide : ¬ Edition.printed .row28 .jh) (sub .jh (by decide)))
  have extra (k : Key) (hk : k ∈ xs) (outside : k ∉ criticalRows) : 5 ≤ xs.length := by
    have n : 4 ≤ (xs.erase k).length := by
      apply criticalFromFits fit (fun t ht => ⟨rfl, printedCritical t ht⟩)
      intro t hcrit gone present
      have different : t ≠ k := by
        intro same
        subst t
        exact outside hcrit
      exact gone ((List.mem_erase_of_ne different).mpr present)
    rw [List.length_erase_of_mem hk] at n
    omega
  rcases lost with h | h
  · exact extra _ h (by decide)
  · exact extra _ h (by decide)

theorem sourceLength : LengthClaim sourceName Edition.editorial :=
  ⟨fun _ _ h small => sourceLengthLower h small, wordSource, sourceWitness, by decide⟩

theorem figureLength : LengthClaim figureName Edition.printed :=
  ⟨fun _ _ h small => figureLengthLower h small, wordFigure, figureWitness, by decide⟩

end Panini.Project3.AllMarkers
