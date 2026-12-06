import EditionProofs
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
namespace Panini.Project3.Edition

private theorem splitMember {α : Type} (x : α) (l : List α) (mem : x ∈ l) :
    ∃ pre post, l = pre ++ x :: post := by
  induction l with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst a
      exact ⟨[],xs,rfl⟩
    · obtain ⟨pre,post,h⟩ := ih tail
      exact ⟨a::pre,post,by simp [h]⟩

/-- Counting distinct required types in a word, by removing just the occurrence
    used for the head of the requirement list. -/
theorem requiredLength {α : Type} (required available : List α) (nd : required.Nodup)
    (incl : ∀ x ∈ required, x ∈ available) : required.length ≤ available.length := by
  induction required generalizing available with
  | nil => simp
  | cons a req ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨left,right,rfl⟩ := splitMember a available (incl a (by simp))
    have rest (x : α) (hx : x ∈ req) : x ∈ left ++ right := by
      have m := incl x (List.mem_cons.mpr (.inr hx))
      rcases List.mem_append.mp m with lm | rm
      · exact List.mem_append.mpr (.inl lm)
      · rcases List.mem_cons.mp rm with eq | tail
        · exact (hnot (eq ▸ hx)).elim
        · exact List.mem_append.mpr (.inr tail)
    have le := ih (left ++ right) hnd rest
    simp only [List.length_cons, List.length_append] at *
    omega

private theorem h_count (w : List Sound) : hOccurrences w = w.count .h := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [hOccurrences, List.count_cons]

private theorem stockLower (m : Matrix) (impossible : ¬ Feasible m (fun _ => False))
    (w : List Sound) (ok : Covers m (fun _ => False) w) : 43 ≤ w.length := by
  obtain ⟨left,right,rfl⟩ := splitMember .h w (ok.1 .h)
  have nonSingle : hOccurrences (left ++ .h :: right) ≠ 1 := fun hh => impossible ⟨_, ok, hh⟩
  rw [h_count] at nonSingle
  have hasH : Sound.h ∈ left ++ right := by
    apply List.count_pos_iff.mp
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ite_true] at *
    omega
  have stillAll (x : Sound) (_ : x ∈ soundTypes) : x ∈ left ++ right := by
    rcases List.mem_append.mp (ok.1 x) with m | m
    · exact List.mem_append.mpr (.inl m)
    · rcases List.mem_cons.mp m with eq | e
      · simpa [eq] using hasH
      · exact List.mem_append.mpr (.inr e)
  have nd : soundTypes.Nodup := by decide
  have n := requiredLength soundTypes (left ++ right) nd stillAll
  change 42 ≤ (left ++ right).length at n
  simp only [List.length_cons,List.length_append] at *
  omega

theorem stockFromFixedAndRepair (m : Matrix) (ends : FixedEnds m historicEnd)
    (repair : RepairClaim m) : StockClaim m := by
  have complete : CompleteWord historicalWord := by change ∀ s, s ∈ historicalWord; decide
  have ok : Covers m (fun _ => False) historicalWord := by
    refine ⟨complete, ?_⟩
    intro k _
    obtain ⟨lo,hi,lt,le,_,spec⟩ := ends k
    let leading := historicalWord.take hi
    have len : leading.length = hi := by simp [leading, Nat.min_eq_left le]
    have nonempty : leading.drop lo ≠ [] := by
      intro em
      have eq := congrArg List.length em
      simp only [List.length_drop, len, List.length_nil] at eq
      omega
    refine ⟨leading.take lo, leading.drop lo, historicalWord.drop hi, ?_, nonempty,
      fun x => (spec x).symm⟩
    rw [List.take_append_drop, List.take_append_drop]
  exact ⟨by decide, by decide, ok,
    ⟨⟨historicalWord,ok,by decide⟩, fun w hw => stockLower m repair.1 w hw⟩⟩

end Panini.Project3.Edition
