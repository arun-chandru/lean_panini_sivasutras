import EditionProofs
import IntervalObstruction
import RepairData

/-! Classification of two-row repairs at the two independently specified
    source tables. The upper certificates use checked intervals for all 39
    retained requirements. The lower certificates apply to words of any length. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000
namespace Panini.Project3.RepairProof
open Panini.Project3 Panini.Project3.Edition

private def facts (m : Matrix) (t : Arm) : Prop :=
  (m t.a .h ∧ m t.b .h ∧ m t.c .h) ∧
  (m t.a t.x ∧ ¬ m t.b t.x ∧ ¬ m t.c t.x) ∧
  (m t.b t.y ∧ ¬ m t.a t.y ∧ ¬ m t.c t.y) ∧
  (m t.c t.z ∧ ¬ m t.a t.z ∧ ¬ m t.b t.z)

private instance (m : Matrix) [∀ k s, Decidable (m k s)] (t : Arm) :
    Decidable (facts m t) := by unfold facts; infer_instance
private instance (a b i j : Key) : Decidable (IsPair a b i j) := by
  unfold IsPair; infer_instance
private instance (a b : Key) : Decidable (GoodPair a b) := by
  unfold GoodPair; infer_instance

private theorem editorialFacts : ∀ t ∈ obstructions, facts editorial t := by decide
private theorem printedFacts : ∀ t ∈ obstructions, facts printed t := by decide

private def clearOf (t : Arm) (a b : Key) : Prop :=
  (t.a ≠ a ∧ t.a ≠ b) ∧ (t.b ≠ a ∧ t.b ≠ b) ∧ (t.c ≠ a ∧ t.c ≠ b)

private instance (t : Arm) (a b : Key) : Decidable (clearOf t a b) := by
  unfold clearOf; infer_instance

/-- The screen includes pairs involving h-free rows and repeated keys. -/
private theorem pairScreen : ∀ a b : Key,
    (decide (GoodPair a b) || obstructions.any (fun t => decide (clearOf t a b))) = true := by
  intro a
  cases a <;> decide

private theorem pairNecessary {m : Matrix} (hf : ∀ t ∈ obstructions, facts m t)
    (a b : Key) (f : Feasible m (fun k => k = a ∨ k = b)) : GoodPair a b := by
  by_cases bad : GoodPair a b
  · exact bad
  apply False.elim
  have survives : obstructions.any (fun t => decide (clearOf t a b)) = true := by
    simpa [bad] using pairScreen a b
  obtain ⟨t, ht, surviving⟩ := List.any_eq_true.mp survives
  have clear : clearOf t a b := of_decide_eq_true surviving
  obtain ⟨w, covers, hc⟩ := f
  have retain (i : Key) (hi : i ≠ a ∧ i ≠ b) : Realizes w (m i) :=
    covers.2 i (fun e => e.elim hi.1 hi.2)
  obtain ⟨hub, x, y, z⟩ := hf t ht
  exact three_private_impossible hc (retain _ clear.1) (retain _ clear.2.1)
    (retain _ clear.2.2) hub x y z

private theorem weaken {m : Matrix} {d more : Key → Prop} (f : Feasible m d)
    (incl : ∀ k, d k → more k) : Feasible m more := by
  obtain ⟨w, c, hc⟩ := f
  exact ⟨w, ⟨c.1, fun k visible => c.2 k (fun z => visible (incl k z))⟩, hc⟩

private def validSpan (w target : List Sound) (p : Nat × Nat) : Prop :=
  let block := (w.drop p.1).take p.2
  block ≠ [] ∧ ∀ s : Sound, s ∈ block ↔ s ∈ target

private instance (w target : List Sound) (p : Nat × Nat) :
    Decidable (validSpan w target p) := by unfold validSpan; infer_instance

private theorem spanRealizes {w target : List Sound} {p : Nat × Nat}
    (ok : validSpan w target p) : Realizes w (fun s => s ∈ target) := by
  refine ⟨w.take p.1, (w.drop p.1).take p.2, (w.drop p.1).drop p.2, ?_, ok.1, ok.2⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

private def certificate (rows : Key → List Sound) (a b : Key)
    (w : List Sound) (spans : Key → Nat × Nat) : Prop :=
  hOccurrences w = 1 ∧ (∀ s : Sound, s ∈ w) ∧
    ∀ k, k ≠ a → k ≠ b → validSpan w (rows k) (spans k)

private theorem certificateFeasible {rows : Key → List Sound} {a b : Key}
    {w : List Sound} {spans : Key → Nat × Nat} (ok : certificate rows a b w spans) :
    Feasible (fun k s => s ∈ rows k) (fun k => k = a ∨ k = b) := by
  refine ⟨w, ⟨ok.2.1, ?_⟩, ok.1⟩
  intro k h
  exact spanRealizes (ok.2.2 k (fun ea => h (Or.inl ea)) (fun eb => h (Or.inr eb)))

/-- A checked certificate for every retained class, on each printed and editorial reading. -/
private theorem aT_haSh_editorial : certificate editorialRow .aT .haSh aTHaSh aTHaShEditorialSpan := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

private theorem aT_haSh_printed : certificate printedRow .aT .haSh aTHaSh aTHaShPrintedSpan := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

private theorem iN_haSh_editorial : certificate editorialRow .iN .haSh iNHaSh iNHaShEditorialSpan := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

private theorem iN_haSh_printed : certificate printedRow .iN .haSh iNHaSh iNHaShPrintedSpan := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

private theorem jhaL_shaL_editorial : certificate editorialRow .jhaL .shaL jhaLShaL jhaLShaLEditorialSpan := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

private theorem jhaL_shaL_printed : certificate printedRow .jhaL .shaL jhaLShaL jhaLShaLPrintedSpan := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

private theorem withPair {m : Matrix} {a b i j : Key}
    (found : Feasible m (fun k => k = i ∨ k = j)) (p : IsPair a b i j) :
    Feasible m (fun k => k = a ∨ k = b) := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact found
  · exact weaken found (fun _ h => h.symm)

private theorem repair {m : Matrix} (hf : ∀ t ∈ obstructions, facts m t)
    (f₁ : Feasible m (fun k => k = .aT ∨ k = .haSh))
    (f₂ : Feasible m (fun k => k = .iN ∨ k = .haSh))
    (f₃ : Feasible m (fun k => k = .jhaL ∨ k = .shaL)) : RepairClaim m := by
  have one (i : Key) (possible : Feasible m (fun k => k = i)) : False := by
    have necessary := pairNecessary hf i .aL (weaken possible (fun _ e => Or.inl e))
    have bad : ¬ GoodPair i .aL := by cases i <;> decide
    exact bad necessary
  refine ⟨fun none => one .aL (weaken none (fun _ e => False.elim e)), one, ?_⟩
  intro a b _
  refine ⟨pairNecessary hf a b, ?_⟩
  intro good
  rcases good with h | h | h
  · exact withPair f₁ h
  · exact withPair f₂ h
  · exact withPair f₃ h

theorem editorialRepair : RepairClaim editorial :=
  repair editorialFacts (certificateFeasible aT_haSh_editorial)
    (certificateFeasible iN_haSh_editorial) (certificateFeasible jhaL_shaL_editorial)

theorem printedRepair : RepairClaim printed :=
  repair printedFacts (certificateFeasible aT_haSh_printed)
    (certificateFeasible iN_haSh_printed) (certificateFeasible jhaL_shaL_printed)

end Panini.Project3.RepairProof
