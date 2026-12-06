import IntervalObstruction
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Panini.Project3.Companion

/-- An occurrence of a sound that is permitted at most once fixes its index
    throughout the word. Other sounds may repeat arbitrarily often. -/
theorem unique_index {α : Type} [BEq α] [LawfulBEq α] {x : α} {w : List α} {i j : Nat}
    (hc : w.count x < 2) (hi : w[i]? = some x) (hj : w[j]? = some x) : i = j := by
  induction w generalizing i j with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have e : a = x := by simpa using hi
        subst a
        have htail : 0 < w.count x := List.count_pos_iff.mpr
          (List.mem_iff_getElem?.mpr ⟨j, by simpa using hj⟩)
        simp [List.count_cons] at hc
        omega
    | succ i =>
      cases j with
      | zero =>
        have e : a = x := by simpa using hj
        subst a
        have htail : 0 < w.count x := List.count_pos_iff.mpr
          (List.mem_iff_getElem?.mpr ⟨i, by simpa using hi⟩)
        simp [List.count_cons] at hc
        omega
      | succ j =>
        have le : w.count x ≤ (a :: w).count x := by rw [List.count_cons]; omega
        exact congrArg Nat.succ (ih (by omega) (by simpa using hi) (by simpa using hj))

structure Segment {α : Type} (w : List α) (p : α → Prop) where
  lo : Nat
  hi : Nat
  exactSet : ∀ x, p x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ w[i]? = some x

private theorem segmentExists {α : Type} {w : List α} {p : α → Prop} (h : Realizes w p) :
    Nonempty (Segment w p) := by
  obtain ⟨lo,hi,hx⟩ := RepairProof.realizes_positions h
  exact ⟨⟨lo,hi,hx⟩⟩

private def Inside {α : Type} {w : List α} {p : α → Prop} (a : Segment w p) (i : Nat) :=
  a.lo ≤ i ∧ i < a.hi

private theorem pick {α : Type} {w : List α} {p : α → Prop} (a : Segment w p)
    {x : α} (hx : p x) : ∃ i, Inside a i ∧ w[i]? = some x := by
  obtain ⟨i,lo,hi,e⟩ := (a.exactSet x).mp hx
  exact ⟨i,⟨lo,hi⟩,e⟩

private theorem outside {α : Type} {w : List α} {p : α → Prop} (a : Segment w p)
    {x : α} {i : Nat} (hx : ¬ p x) (e : w[i]? = some x) : ¬ Inside a i :=
  fun h => hx ((a.exactSet x).mpr ⟨i,h.1,h.2,e⟩)

private def Apart (c i j : Nat) := (i < c ∧ c < j) ∨ (j < c ∧ c < i)

private theorem apart {α : Type} {w : List α} {p q : α → Prop}
    {a : Segment w p} {b : Segment w q} {c i j : Nat}
    (ca : Inside a c) (cb : Inside b c) (ia : Inside a i) (ib : ¬ Inside b i)
    (jb : Inside b j) (ja : ¬ Inside a j) : Apart c i j := by
  unfold Inside at *
  unfold Apart
  omega

private theorem centerIn {α : Type} [BEq α] [LawfulBEq α] {w : List α} {p : α → Prop}
    (a : Segment w p) {x : α} {c : Nat} (hc : w.count x < 2)
    (e : w[c]? = some x) (hx : p x) : Inside a c := by
  obtain ⟨i,hi,ei⟩ := pick a hx
  have same := unique_index hc ei e
  simpa [same] using hi

private def memberOf {sz : Band → Nat} (f : Five) (x : Letter sz) := x.1 ∈ bands f

/-- Place a representative vowel and sibilant in the two classes aM and śaL
    respectively. Their unique common hub separates those two occurrences.
    The crossed classes aŚ and jhaL must then find every voiced stop on
    opposite sides. The h-free yaY interval forces one more entire band. -/
theorem geometryLower (sz : Band → Nat) (positive : ∀ g, 0 < sz g) (hubSize : sz .hub = 1)
    (w : List (Letter sz)) (hw : FiveWord sz w) :
    AtLeastOneMore (fun x => w.count x) [.hub] ∨
    AtLeastOneMore (fun x => w.count x) [.voiced,.semiNasal] ∨
    AtLeastOneMore (fun x => w.count x) [.voiced,.voiceless] := by
  let first (g : Band) : Letter sz := ⟨g, ⟨0, positive g⟩⟩
  let h := first .hub
  let v := first .vowel
  let s := first .sibilant
  have base (x : Letter sz) : 1 ≤ w.count x := List.count_pos_iff.mpr (hw.1 x)
  by_cases hh : 2 ≤ w.count h
  · left
    intro x
    by_cases g : x.1 = .hub
    · have same : x = h := by
        obtain ⟨g', i⟩ := x
        change g' = .hub at g
        subst g'
        have ei : i = (⟨0, positive .hub⟩ : Fin (sz .hub)) := by
          apply Fin.ext
          have lt := i.isLt
          omega
        cases ei
        rfl
      simpa [g, same, h, first] using hh
    · simpa [g] using base x
  have only : w.count h < 2 := by omega
  obtain ⟨c, eh⟩ := List.mem_iff_getElem?.mp (hw.1 h)
  have regions (f : Five) : Nonempty (Segment w (memberOf f)) := segmentExists (hw.2 f)
  obtain ⟨a⟩ := regions .aM
  obtain ⟨d⟩ := regions .shaL
  obtain ⟨b⟩ := regions .aSh
  obtain ⟨j⟩ := regions .jhaL
  obtain ⟨y⟩ := regions .yaY
  have ac := centerIn a only eh (by simp [memberOf,bands,h,first])
  have dc := centerIn d only eh (by simp [memberOf,bands,h,first])
  have bc := centerIn b only eh (by simp [memberOf,bands,h,first])
  have jc := centerIn j only eh (by simp [memberOf,bands,h,first])
  have yc := outside y (x:=h) (by simp [memberOf,bands,h,first]) eh
  obtain ⟨iv, av, ev⟩ := pick a (x:=v) (by simp [memberOf,bands,v,first])
  obtain ⟨isib, ds, es⟩ := pick d (x:=s) (by simp [memberOf,bands,s,first])
  have dv := outside d (x:=v) (by simp [memberOf,bands,v,first]) ev
  have asib := outside a (x:=s) (by simp [memberOf,bands,s,first]) es
  have bs := outside b (x:=s) (by simp [memberOf,bands,s,first]) es
  have jv := outside j (x:=v) (by simp [memberOf,bands,v,first]) ev
  have vs := apart ac dc av dv ds asib
  have voiced (z : Letter sz) (gz : z.1 = .voiced) : 2 ≤ w.count z := by
    obtain ⟨ib, bz, eb⟩ := pick b (x:=z) (by simp [memberOf,bands,gz])
    obtain ⟨ij, jz, ej⟩ := pick j (x:=z) (by simp [memberOf,bands,gz])
    have dz := outside d (x:=z) (by simp [memberOf,bands,gz]) eb
    have az := outside a (x:=z) (by simp [memberOf,bands,gz]) ej
    have zs := apart bc dc bz dz ds bs
    have zv := apart jc ac jz az av jv
    by_cases single : w.count z < 2
    · have eq := unique_index single eb ej
      unfold Apart at vs zs zv
      omega
    · omega
  have incompatible (x k : Letter sz) (gx : x.1 = .semiNasal) (gk : k.1 = .voiceless)
      (oneX : w.count x < 2) (oneK : w.count k < 2) : False := by
    obtain ⟨ix, ax, ex⟩ := pick a (x:=x) (by simp [memberOf,bands,gx])
    obtain ⟨ik, jk, ek⟩ := pick j (x:=k) (by simp [memberOf,bands,gk])
    have dx := outside d (x:=x) (by simp [memberOf,bands,gx]) ex
    have ak := outside a (x:=k) (by simp [memberOf,bands,gk]) ek
    have xs := apart ac dc ax dx ds asib
    have kv := apart jc ac jk ak av jv
    have yx := centerIn y oneX ex (by simp [memberOf,bands,gx])
    have yk := centerIn y oneK ek (by simp [memberOf,bands,gk])
    unfold Inside at yc yx yk
    unfold Apart at vs xs kv
    omega
  right
  by_cases allB : ∀ x : Letter sz, x.1 = .semiNasal → 2 ≤ w.count x
  · left
    intro x
    by_cases hz : x.1 = .voiced
    · simpa [hz] using voiced x hz
    by_cases hb : x.1 = .semiNasal
    · simpa [hb] using allB x hb
    · simpa [hz,hb] using base x
  · right
    have allK (k : Letter sz) (gk : k.1 = .voiceless) : 2 ≤ w.count k := by
      by_cases oneK : w.count k < 2
      · exfalso
        apply allB
        intro x gx
        by_cases oneX : w.count x < 2
        · exact False.elim (incompatible x k gx gk oneX oneK)
        · omega
      · omega
    intro x
    by_cases hz : x.1 = .voiced
    · simpa [hz] using voiced x hz
    by_cases hk : x.1 = .voiceless
    · simpa [hk] using allK x hk
    · simpa [hz,hk] using base x

end Panini.Project3.Companion
