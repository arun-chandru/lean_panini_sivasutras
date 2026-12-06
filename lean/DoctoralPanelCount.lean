import DoctoralPanelCountSpec
import DoctoralPanel

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Panini.Project3.DoctoralPanel.Counts
open Edition

private theorem decode (f : Slot → Slot) : assign (encode f) = f := by
  funext i
  cases i <;> rfl

private theorem completeSlots (i : Slot) : i ∈ slots := by cases i <;> decide

private theorem complete (t : Table) : t ∈ allTables := by
  rcases t with ⟨a,b,c,d⟩
  exact List.mem_flatMap.mpr ⟨a,completeSlots a,List.mem_flatMap.mpr
    ⟨b,completeSlots b,List.mem_flatMap.mpr ⟨c,completeSlots c,List.mem_map.mpr ⟨d,completeSlots d,rfl⟩⟩⟩⟩

private theorem pairs (t : Table) : valid t = true ↔ OneToOne (assign t) := by
  simp only [valid,decide_eq_true_eq]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ i j h
    cases i <;> cases j <;> simp_all [assign,Ne.symm]
  · intro inj
    exact ⟨fun e => Slot.noConfusion (inj .e .o e),
      fun e => Slot.noConfusion (inj .e .ai e),fun e => Slot.noConfusion (inj .e .au e),
      fun e => Slot.noConfusion (inj .o .ai e),fun e => Slot.noConfusion (inj .o .au e),
      fun e => Slot.noConfusion (inj .ai .au e)⟩

private theorem perm (f : Slot → Slot) : encode f ∈ permutations ↔ OneToOne f := by
  simp [permutations,complete,pairs,decode]

private theorem obs {m : Matrix} (sched : ScheduleClaim m) (f : Slot → Slot) :
    Observes m f ↔ f .au = .au := by
  constructor
  · intro h
    have hA := h .auA ⟨0,by decide⟩
    rcases hA with ⟨op,active,hA⟩
    rw [(sched.1 ..).mp active] at hA
    change outputPair (f .au) ++ [.s .a] = [.longA,.s .v,.s .a] at hA
    cases hj : f .au <;> simp_all [outputPair]
  · intro fixed b _
    refine ⟨predicted f (boundary b),(sched.1 ..).mpr rfl,?_⟩
    cases b with
    | priorEA => rfl
    | auA => change outputPair (f .au) ++ [.s .a] = _; rw [fixed]; rfl
    | auI => change outputPair (f .au) ++ [.s .i] = _; rw [fixed]; rfl
    | auU => change outputPair (f .au) ++ [.s .u] = _; rw [fixed]; rfl

theorem patel : PatelClaim := by
  refine ⟨rfl,decode,by decide,by decide,by decide,by decide,?_⟩
  intro m hm f
  have sched : ScheduleClaim m := by rcases hm with rfl | rfl; exact editorialSchedule; exact printedSchedule
  refine ⟨obs sched f,perm f,?_⟩
  rw [compatible,List.mem_filter,perm,obs sched]
  change (OneToOne f ∧ (f .au == .au) = true) ↔ _
  simp

end Panini.Project3.DoctoralPanel.Counts
