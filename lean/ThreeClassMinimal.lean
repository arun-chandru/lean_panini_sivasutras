import ThreeClassMinimalSpec
import StockBase

set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.ThreeClass

theorem twoSets : TwoSetClaim := by
  classical
  intro α alphabet p q all hp hq
  let yesP := fun x => decide (p x)
  let yesQ := fun x => decide (q x)
  let withP := alphabet.filter yesP
  let withoutP := alphabet.filter (fun x => !yesP x)
  let a := withP.filter (fun x => !yesQ x)
  let b := withP.filter yesQ
  let c := withoutP.filter yesQ
  let d := withoutP.filter (fun x => !yesQ x)
  have ab : (a ++ b).Perm withP :=
    (List.perm_append_comm ..).trans (List.filter_append_perm yesQ withP)
  have cd : (c ++ d).Perm withoutP := List.filter_append_perm yesQ withoutP
  have perm : ((a ++ b) ++ (c ++ d)).Perm alphabet :=
    (ab.append cd).trans (List.filter_append_perm yesP alphabet)
  have pm (x : α) : x ∈ a ++ b ↔ p x := by
    rw [ab.mem_iff]
    simp [withP,yesP,all x]
  have qm (x : α) : x ∈ b ++ c ↔ q x := by
    by_cases hx : p x <;> simp [b,c,withP,withoutP,yesP,yesQ,all x,hx]
  obtain ⟨xp,ep⟩ := hp
  obtain ⟨xq,eq⟩ := hq
  refine ⟨_,perm,⟨[],a++b,c++d,rfl,?_,pm⟩,⟨a,b++c,d,by simp [List.append_assoc],?_,qm⟩⟩
  · intro empty
    have hm := (pm xp).mpr ep
    simp [empty] at hm
  · intro empty
    have hm := (qm xq).mpr eq
    simp [empty] at hm

private def others : Row → Row × Row
  | .aSh => (.jhaL,.yaY)
  | .jhaL => (.aSh,.yaY)
  | .yaY => (.aSh,.jhaL)

private theorem proper {m : Matrix} (agree : FiveAgreement m) : ProperSubsystemClaim m := by
  intro dropped
  let p := fun r => m (fiveKey (five r))
  have nonempty (r : Row) : ∃ x, p r x := by
    refine ⟨.jh,(agree (five r) .jh).mpr ?_⟩
    cases r <;> decide
  obtain ⟨w,perm,first,second⟩ := twoSets Sound Edition.soundTypes
    (p (others dropped).1) (p (others dropped).2) Edition.sound_mem (nonempty _) (nonempty _)
  constructor
  · refine ⟨w,⟨fun x => perm.mem_iff.mpr (Edition.sound_mem x),?_,?_⟩,?_⟩
    · change (w.filter _).length = 1
      have e := (perm.filter (fun x => match x with | Sound.h => true | _ => false)).length_eq
      exact e
    · intro r ne
      have cases' : r = (others dropped).1 ∨ r = (others dropped).2 := by
        cases r <;> cases dropped <;> simp_all [others]
      rcases cases' with h|h
      · subst r; exact first
      · subst r; exact second
    · exact perm.length_eq
  · intro w hw
    exact Edition.requiredLength Edition.soundTypes w (by decide) (fun x _ => hw.1 x)

theorem editorialProper : ProperSubsystemClaim Edition.editorial := proper Edition.fiveEditorial
theorem printedProper : ProperSubsystemClaim Edition.printed := proper Edition.fivePrinted

end Panini.Project3.ThreeClass
