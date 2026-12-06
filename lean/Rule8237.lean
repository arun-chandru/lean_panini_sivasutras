import Rule8237Spec
import EditionProofs

/-! Exact finite candidate census, complete window comparison and a fixed
    Sanskrit derivational suffix. All computation reduces in the kernel. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
namespace Panini.Project3.Rule8237
open Edition

private instance (x out : Sound) : Decidable (Candidate editorial x out) := by
  unfold Candidate sameStopPlace
  infer_instance

private instance (x out : Sound) : Decidable (Candidate printed x out) := by
  unfold Candidate sameStopPlace
  infer_instance

theorem candidateTables : CandidateClaim := by
  constructor <;> intro x <;> cases x <;> decide

private theorem changes {x : Sound} (hx : editorial .baSh x) : aspirate x ≠ x := by
  revert hx
  cases x <;> decide

private theorem inputEligible {w : Window} (h : Enabled w) : editorial .baSh w.site :=
  h.2.2.2.2

private theorem sourceSelected (p : Policy) {x out : Sound} (hx : editorial .baSh x) :
    Selected editorial p x out ↔ out = aspirate x := by
  have h := changes hx
  cases p <;> simp [Selected, candidateTables.1, hx, Ne.symm h] <;> grind

private theorem wideChange {x out : Sound} (hx : editorial .baSh x) :
    Selected printed .requireChange x out ↔ out = aspirate x := by
  have h := changes hx
  simp [Selected, candidateTables.2, hx] <;> grind

private theorem wideIdentity {x out : Sound} (hx : editorial .baSh x) :
    Selected printed .identityFirst x out ↔ out = x := by
  simp [Selected, candidateTables.2, hx] <;> grind

private theorem widePlace {x out : Sound} (hx : editorial .baSh x) :
    Selected printed .placeOnly x out ↔ out = x ∨ out = aspirate x := by
  simp [Selected, candidateTables.2, hx, or_comm]

theorem windowComparison : WindowClaim := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p w out
    by_cases h : Enabled w
    · simpa [Step, h] using (sourceSelected p (out := out) (inputEligible h))
    · simp [Step, h]
  · intro w out
    by_cases h : Enabled w
    · simp [Step, h, wideChange (inputEligible h),
        sourceSelected .requireChange (inputEligible h)]
    · simp [Step, h]
  · intro w out
    by_cases h : Enabled w
    · simpa [Step, h] using (wideIdentity (out := out) (inputEligible h))
    · simp [Step, h]
  · intro w out
    by_cases h : Enabled w
    · simpa [Step, h] using (widePlace (out := out) (inputEligible h))
    · simp [Step, h]

private theorem budhActive : Enabled (budh .s) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · change editorial .jhaRetroS .dh
    decide
  · change editorial .baSh .b
    decide

private theorem budhOther : ¬ Enabled (budh .other) := by
  simp [Enabled, budh, licensedFollowing]

private theorem dentalUnique (out : Sound) :
    KharStopStep .dh .dentalS out ↔ out = .t := by
  unfold KharStopStep sameStopPlace
  cases out <;> decide

private theorem futureFactor (m : Matrix) (p : Policy) (surface : List Sound) :
    BudhFuture m p surface ↔ ∃ onset : Sound,
      Step m p (budh .s) onset ∧ surface = futureForm onset := by
  constructor
  · rintro ⟨onset, dental, step, hd, e⟩
    have h := (dentalUnique dental).mp hd
    subst dental
    exact ⟨onset, step, e⟩
  · rintro ⟨onset, step, e⟩
    exact ⟨onset, .t, step, (dentalUnique _).mpr rfl, e⟩

private theorem sourceBudh (p : Policy) (out : Sound) :
    Step editorial p (budh .s) out ↔ out = .bh := by
  rw [windowComparison.1]
  simp [budhActive]
  rfl

private theorem printedBoth (out : Sound) :
    Step printed .placeOnly (budh .s) out ↔ out = .b ∨ out = .bh := by
  rw [windowComparison.2.2.2]
  simp [budhActive]
  rfl

theorem futureComparison : FutureClaim := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p surface
    simp [futureFactor, sourceBudh]
  · intro surface
    simp [futureFactor, windowComparison.2.1, sourceBudh]
  · intro surface
    simp [futureFactor, windowComparison.2.2.1, budh]
  · intro surface
    rw [futureFactor]
    constructor
    · rintro ⟨onset, hs, eq⟩
      rcases (printedBoth onset).mp hs with h | h
      · subst onset
        exact Or.inr eq
      · subst onset
        exact Or.inl eq
    · intro h
      rcases h with h | h
      · exact ⟨.bh, (printedBoth .bh).mpr (Or.inr rfl), h⟩
      · exact ⟨.b, (printedBoth .b).mpr (Or.inl rfl), h⟩
  · decide

theorem contextControls : ControlClaim := by
  refine ⟨budhActive, budhOther, ?_, ?_⟩ <;>
    intro p out <;> simp [Step, budhOther] <;> rfl

theorem checked : RuleClaim :=
  ⟨candidateTables, windowComparison, futureComparison, contextControls⟩

end Panini.Project3.Rule8237
