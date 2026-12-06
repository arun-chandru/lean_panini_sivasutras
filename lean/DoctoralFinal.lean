import DoctoralFinalSpec
import DoctoralMarkerReadback

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
namespace Panini.Project3.AllMarkers
open Edition

private theorem eligibleIff (x : Sound) :
    x ∈ eligibleFinals ↔ editorial .haL x ∧ x ≠ .h := by
  cases x <;> decide

private theorem extendSame (p : Sound → Prop) (pre : List Sound) (x : Sound)
    (hp : ∀ s, p s ↔ s ∈ pre) (hx : p x) : ∀ s, p s ↔ s ∈ pre ++ [x] := by
  intro s
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · exact fun h => Or.inl ((hp s).mp h)
  · rintro (h | rfl)
    · exact (hp s).mpr h
    · exact hx

private theorem sourceRows (x : Sound) (hx : x ∈ eligibleFinals) (k : Key) (hk : k ∉ damaged) :
    RowOK (finalVariant wordSource x) (sourceName k) (editorial k) := by
  have base := sourceWitness.2.2.2 k hk
  cases k <;> try exact base
  case aL =>
    refine ⟨by exact of_decide_eq_true rfl, by exact of_decide_eq_true rfl, rfl, ?_⟩
    apply extendSame _ (wordSource.word.take 42) x
    · decide
    · have hall : ∀ s, editorial .aL s := by decide
      exact hall x
  case haL =>
    refine ⟨by exact of_decide_eq_true rfl, by exact of_decide_eq_true rfl, rfl, ?_⟩
    apply extendSame _ ((wordSource.word.take 42).drop 9) x
    · decide
    · exact ((eligibleIff x).mp hx).1
  all_goals exact False.elim (hk (by decide))

private theorem sourceClassification (x : Sound) :
    Fits (finalVariant wordSource x) sourceName editorial damaged ↔ x ∈ eligibleFinals := by
  constructor
  · intro hf
    apply (eligibleIff x).mpr
    constructor
    · have hr := hf.2.2.2 .haL (by decide)
      apply (hr.2.2.2 x).mpr
      change x ∈ (wordSource.word.take 42).drop 9 ++ [x]
      simp
    · intro e
      subst x
      exact (by decide : hOccurrences (finalVariant wordSource .h).word ≠ 1) hf.2.2.1
  · intro hx
    refine ⟨sourceWitness.1, ?_, ?_, sourceRows x hx⟩
    · have hp : ∀ s : Sound, s ∈ wordSource.word.take 42 := by decide
      exact fun s => List.mem_append_left _ (hp s)
    · cases x <;> first | rfl | exact False.elim ((by decide : Sound.h ∉ eligibleFinals) hx)

private theorem figureRows (x : Sound) (hx : x ∈ eligibleFinals) (k : Key) (hk : k ∉ damaged) :
    RowOK (finalVariant wordFigure x) (figureName k) (printed k) := by
  have base := figureWitness.2.2.2 k hk
  cases k <;> try exact base
  case aL =>
    refine ⟨by exact of_decide_eq_true rfl, by exact of_decide_eq_true rfl, rfl, ?_⟩
    apply extendSame _ (wordFigure.word.take 42) x
    · decide
    · have hall : ∀ s, printed .aL s := by decide
      exact hall x
  case haL =>
    refine ⟨by exact of_decide_eq_true rfl, by exact of_decide_eq_true rfl, rfl, ?_⟩
    apply extendSame _ ((wordFigure.word.take 42).drop 9) x
    · decide
    · exact ((eligibleIff x).mp hx).1
  all_goals exact False.elim (hk (by decide))

private theorem figureClassification (x : Sound) :
    Fits (finalVariant wordFigure x) figureName printed damaged ↔ x ∈ eligibleFinals := by
  constructor
  · intro hf
    apply (eligibleIff x).mpr
    constructor
    · have hr := hf.2.2.2 .haL (by decide)
      apply (hr.2.2.2 x).mpr
      change x ∈ (wordFigure.word.take 42).drop 9 ++ [x]
      simp
    · intro e
      subst x
      exact (by decide : hOccurrences (finalVariant wordFigure .h).word ≠ 1) hf.2.2.1
  · intro hx
    refine ⟨figureWitness.1, ?_, ?_, figureRows x hx⟩
    · have hp : ∀ s : Sound, s ∈ wordFigure.word.take 42 := by decide
      exact fun s => List.mem_append_left _ (hp s)
    · cases x <;> first | rfl | exact False.elim ((by decide : Sound.h ∉ eligibleFinals) hx)

theorem finals : FinalClaim := by
  exact ⟨by decide, by decide, eligibleIff, sourceClassification, figureClassification⟩

end Panini.Project3.AllMarkers
