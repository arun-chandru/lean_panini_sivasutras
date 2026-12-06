import EditionProofs
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
namespace Panini.Project3.Edition

/-- A complete exact suffix of a prefix must lie inside its longest terminal run
    of permitted sounds. This reduces the exhaustive endpoint check to 44
    candidate ends, irrespective of how many left edges yield the same set. -/
private theorem mem_prefixRun {α : Type} (ok : α → Bool) (left right : List α)
    (h : ∀ s ∈ left, ok s = true) {x : α} (hx : x ∈ left) :
    x ∈ (left ++ right).takeWhile ok := by
  induction left with
  | nil => simp at hx
  | cons a tl ih =>
    have ha := h a (by simp)
    have ht : ∀ s ∈ tl, ok s = true := fun s hs => h s (by simp [hs])
    simp only [List.cons_append, List.takeWhile_cons, ha, if_true]
    rcases List.mem_cons.mp hx with e | e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (ih ht e))

private def canEnd (row : List Sound) (hi : Nat) : Prop :=
  ∀ s ∈ row, s ∈ (historicalWord.take hi).reverse.takeWhile (fun x => decide (x ∈ row))
private instance (row : List Sound) (hi : Nat) : Decidable (canEnd row hi) := by
  unfold canEnd
  infer_instance

private theorem requires_end (row : List Sound) (lo hi : Nat)
    (eqv : ∀ s : Sound, s ∈ row ↔ s ∈ (historicalWord.take hi).drop lo) :
    canEnd row hi := by
  let whole := historicalWord.take hi
  let part := whole.drop lo
  have split : whole.reverse = part.reverse ++ (whole.take lo).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  intro s hs
  change s ∈ whole.reverse.takeWhile _
  rw [split]
  apply mem_prefixRun
  · intro x hx
    apply decide_eq_true
    exact (eqv x).mpr (List.mem_reverse.mp hx)
  · exact List.mem_reverse.mpr ((eqv s).mp hs)

/-- One independently checkable class forces each of the fourteen ends. -/
def endRules : List (Nat × Key) := [(3, .aNFirst), (5, .aK), (7, .eNg), (9, .aC), (13, .aT), (14, .aNSecond), (19, .aM), (21, .yaPalN), (24, .jhaRetroS), (29, .aSh), (37, .chaV), (39, .khaY), (42, .khaR), (43, .jhaL)]

private theorem rowIndexCovered :
    ∀ row ∈ List.range 15, 0 < row →
      ∃ t ∈ endRules, t.1 = (throughLine row).length := by decide

private theorem allEndsForced (rows : Key → List Sound)
    (cert : ∀ t ∈ endRules, ∀ hi ∈ List.range 44, canEnd (rows t.2) hi → hi = t.1)
    (allowed : Nat → Prop)
    (fixed : FixedEnds (fun k s => s ∈ rows k) allowed) :
    ∀ n, historicEnd n → allowed n := by
  rintro n ⟨i, ipos, ibound, rfl⟩
  change i ≤ 14 at ibound
  obtain ⟨t, ht, eq⟩ := rowIndexCovered i (List.mem_range.mpr (by omega)) ipos
  obtain ⟨lo, hi, _, bound, eligible, exactSet⟩ := fixed t.2
  change hi ≤ 43 at bound
  have endEq := cert t ht hi (List.mem_range.mpr (by omega)) (requires_end _ _ _ exactSet)
  rwa [endEq, eq] at eligible

private def chosenEnd (isPrinted : Bool) (k : Key) : Nat :=
  if isPrinted && decide (k = .row28) then 10 else (reading k).endRow

private def spanFacts (m : Matrix) (isPrinted : Bool) (k : Key) : Prop :=
  let row := chosenEnd isPrinted k
  let hi := (throughLine row).length
  let lo := (reading k).startPos - 1
  0 < row ∧ row ≤ historical.length ∧ lo < hi ∧ hi ≤ historicalWord.length ∧
    ∀ s, m k s ↔ s ∈ (historicalWord.take hi).drop lo

private instance (m : Matrix) [∀ k s, Decidable (m k s)] (flag : Bool) (k : Key) :
    Decidable (spanFacts m flag k) := by unfold spanFacts; infer_instance

theorem editorial_spans (k : Key) : spanFacts editorial false k := by cases k <;> decide
theorem printed_spans (k : Key) : spanFacts printed true k := by cases k <;> decide

private theorem haveFixedEnds (m : Matrix) (flag : Bool) (facts : ∀ k, spanFacts m flag k) :
    FixedEnds m historicEnd := by
  intro k
  obtain ⟨pos, within, lt, le, eq⟩ := facts k
  exact ⟨_, _, lt, le, ⟨_, pos, within, rfl⟩, eq⟩

private theorem editorial_cert :
    ∀ t ∈ endRules, ∀ hi ∈ List.range 44, canEnd (editorialRow t.2) hi → hi = t.1 := by decide
private theorem printed_cert :
    ∀ t ∈ endRules, ∀ hi ∈ List.range 44, canEnd (printedRow t.2) hi → hi = t.1 := by decide

theorem editorialBoundaries : BoundariesClaim editorial :=
  ⟨haveFixedEnds _ false editorial_spans, allEndsForced _ editorial_cert⟩
theorem printedBoundaries : BoundariesClaim printed :=
  ⟨haveFixedEnds _ true printed_spans, allEndsForced _ printed_cert⟩

end Panini.Project3.Edition
