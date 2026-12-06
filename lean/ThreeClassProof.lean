import ThreeClassSpec
import CompanionCost
import SanskritFive

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace Panini.Project3.ThreeClass

private abbrev Member {sz : Band → Nat} (r : Row) (x : Letter sz) :=
  x.1 ∈ bands (five r)

private def InRange (lo hi i : Nat) := lo ≤ i ∧ i < hi

/-- Once z is common to all three intervals, a hub in A and J outside Y
is impossible. V is exclusive to A and S exclusive to J; Y must contain
both a point outside A and a point outside J. Other letters may repeat. -/
private theorem intervals {al ar jl jr yl yr h z v s x k : Nat}
    (ah : InRange al ar h) (jh : InRange jl jr h) (yh : ¬ InRange yl yr h)
    (az : InRange al ar z) (jz : InRange jl jr z) (yz : InRange yl yr z)
    (av : InRange al ar v) (jv : ¬ InRange jl jr v) (yv : ¬ InRange yl yr v)
    (js : InRange jl jr s) (ats : ¬ InRange al ar s) (ys : ¬ InRange yl yr s)
    (yx : InRange yl yr x) (jx : ¬ InRange jl jr x)
    (yk : InRange yl yr k) (ak : ¬ InRange al ar k) : False := by
  unfold InRange at *
  by_cases hv : v < h <;> by_cases hy : h < yl <;> omega

private theorem lower (sz : Band → Nat) (pos : ∀ g, 0 < sz g) (hs : sz .hub = 1)
    (w : List (Letter sz)) (good : Word sz w) :
    AtLeastOneMore (fun x => w.count x) [.hub] ∨
      AtLeastOneMore (fun x => w.count x) [.voiced,.semiNasal] ∨
      AtLeastOneMore (fun x => w.count x) [.voiced,.voiceless] := by
  let first (g : Band) : Letter sz := ⟨g,⟨0,pos g⟩⟩
  let h := first .hub
  have base (x : Letter sz) : 1 ≤ w.count x := List.count_pos_iff.mpr (good.1 x)
  by_cases hh : 2 ≤ w.count h
  · left
    intro x
    by_cases g : x.1 = .hub
    · obtain ⟨t,i⟩ := x
      change t = .hub at g
      subst t
      have hi : i = (⟨0,pos .hub⟩ : Fin (sz .hub)) := by
        apply Fin.ext
        have lt := i.isLt
        omega
      subst i
      simpa [h,first] using hh
    · simpa [g] using base x
  have one : w.count h < 2 := by omega
  obtain ⟨center,eh⟩ := List.mem_iff_getElem?.mp (good.1 h)
  obtain ⟨al,ar,ha⟩ := RepairProof.realizes_positions (good.2 .aSh)
  obtain ⟨jl,jr,hj⟩ := RepairProof.realizes_positions (good.2 .jhaL)
  obtain ⟨yl,yr,hy⟩ := RepairProof.realizes_positions (good.2 .yaY)
  let L (r : Row) := match r with | .aSh => al | .jhaL => jl | .yaY => yl
  let R (r : Row) := match r with | .aSh => ar | .jhaL => jr | .yaY => yr
  have exactSet (r : Row) (x : Letter sz) :
      Member r x ↔ ∃ i, L r ≤ i ∧ i < R r ∧ w[i]? = some x := by
    cases r with | aSh => exact ha x | jhaL => exact hj x | yaY => exact hy x
  have outside (r : Row) {x : Letter sz} {i : Nat} (absent : ¬Member r x)
      (e : w[i]? = some x) : ¬InRange (L r) (R r) i :=
    fun hi => absent ((exactSet r x).mpr ⟨i,hi.1,hi.2,e⟩)
  have inside (r : Row) {x : Letter sz} {i : Nat} (only : w.count x < 2)
      (e : w[i]? = some x) (present : Member r x) : InRange (L r) (R r) i := by
    obtain ⟨j,lj,rj,ej⟩ := (exactSet r x).mp present
    have eq := Companion.unique_index only ej e
    exact eq ▸ ⟨lj,rj⟩
  have pick (r : Row) {x : Letter sz} (present : Member r x) :
      ∃ i, InRange (L r) (R r) i ∧ w[i]? = some x := by
    obtain ⟨j,lj,rj,ej⟩ := (exactSet r x).mp present
    exact ⟨j,⟨lj,rj⟩,ej⟩
  have ah := inside .aSh one eh (by simp [Member,five,bands,h,first])
  have jh := inside .jhaL one eh (by simp [Member,five,bands,h,first])
  have yh := outside .yaY (x:=h) (by simp [Member,five,bands,h,first]) eh
  obtain ⟨v,av,ev⟩ := pick .aSh (x:=first .vowel) (by simp [Member,five,bands,first])
  obtain ⟨s,js,es⟩ := pick .jhaL (x:=first .sibilant) (by simp [Member,five,bands,first])
  obtain ⟨x,yx,ex⟩ := pick .yaY (x:=first .semiNasal) (by simp [Member,five,bands,first])
  obtain ⟨k,yk,ek⟩ := pick .yaY (x:=first .voiceless) (by simp [Member,five,bands,first])
  have jv := outside .jhaL (x:=first .vowel) (by simp [Member,five,bands,first]) ev
  have yv := outside .yaY (x:=first .vowel) (by simp [Member,five,bands,first]) ev
  have ats := outside .aSh (x:=first .sibilant) (by simp [Member,five,bands,first]) es
  have ys := outside .yaY (x:=first .sibilant) (by simp [Member,five,bands,first]) es
  have jx := outside .jhaL (x:=first .semiNasal) (by simp [Member,five,bands,first]) ex
  have ak := outside .aSh (x:=first .voiceless) (by simp [Member,five,bands,first]) ek
  have voiced (t : Letter sz) (gt : t.1 = .voiced) : 2 ≤ w.count t := by
    by_cases once : w.count t < 2
    · obtain ⟨z,ez⟩ := List.mem_iff_getElem?.mp (good.1 t)
      have az := inside .aSh once ez (by simp [Member,five,bands,gt])
      have jz := inside .jhaL once ez (by simp [Member,five,bands,gt])
      have yz := inside .yaY once ez (by simp [Member,five,bands,gt])
      exact False.elim (intervals ah jh yh az jz yz av jv yv js ats ys yx jx yk ak)
    · omega
  have incompatible (b d : Letter sz) (gb : b.1 = .semiNasal) (gd : d.1 = .voiceless)
      (onceB : w.count b < 2) (onceD : w.count d < 2) : False := by
    obtain ⟨i,ei⟩ := List.mem_iff_getElem?.mp (good.1 b)
    obtain ⟨j,ej⟩ := List.mem_iff_getElem?.mp (good.1 d)
    have ai := inside .aSh onceB ei (by simp [Member,five,bands,gb])
    have ji := outside .jhaL (x:=b) (by simp [Member,five,bands,gb]) ei
    have yi := inside .yaY onceB ei (by simp [Member,five,bands,gb])
    have jj := inside .jhaL onceD ej (by simp [Member,five,bands,gd])
    have aj := outside .aSh (x:=d) (by simp [Member,five,bands,gd]) ej
    have yj := inside .yaY onceD ej (by simp [Member,five,bands,gd])
    unfold InRange at ah jh yh ai ji yi jj aj yj
    omega
  right
  by_cases allB : ∀ b : Letter sz, b.1 = .semiNasal → 2 ≤ w.count b
  · left
    intro t
    by_cases gt : t.1 = .voiced
    · simpa [gt] using voiced t gt
    by_cases gb : t.1 = .semiNasal
    · simpa [gb] using allB t gb
    · simpa [gt,gb] using base t
  · right
    have allK (k' : Letter sz) (gk : k'.1 = .voiceless) : 2 ≤ w.count k' := by
      by_cases onceK : w.count k' < 2
      · exfalso
        apply allB
        intro b gb
        by_cases onceB : w.count b < 2
        · exact False.elim (incompatible b k' gb gk onceB onceK)
        · omega
      · omega
    intro t
    by_cases gt : t.1 = .voiced
    · simpa [gt] using voiced t gt
    by_cases gk : t.1 = .voiceless
    · simpa [gk] using allK t gk
    · simpa [gt,gk] using base t

private theorem weaken {sz : Band → Nat} {w : List (Letter sz)} (h : FiveWord sz w) :
    Word sz w := ⟨h.1,fun row => h.2 (five row)⟩

theorem capacity : CapacityClaim := by
  intro sz pos hs cap
  constructor
  · rintro ⟨w,hw,within⟩
    have lift {gs : List Band} (h : AtLeastOneMore (fun x => w.count x) gs) :
        AtLeastOneMore cap gs := fun x => Nat.le_trans (h x) (within x)
    rcases lower sz pos hs w hw with h|h|h
    · exact .inl (lift h)
    · exact .inr (.inl (lift h))
    · exact .inr (.inr (lift h))
  · intro h
    obtain ⟨w,ok,within⟩ := Companion.capacityUpper sz pos cap h
    exact ⟨w,weaken ok,within⟩

private theorem countCompletion {α : Type} [DecidableEq α] (l w : List α)
    (within : ∀ x, l.count x ≤ w.count x) : ∃ rest, w.Perm (l ++ rest) := by
  induction l generalizing w with
  | nil => exact ⟨w,List.Perm.refl _⟩
  | cons a l ih =>
    have ha := within a
    simp only [List.count_cons,beq_self_eq_true,ite_true] at ha
    have hm : a ∈ w := List.count_pos_iff.mp (by omega)
    have tail (x : α) : l.count x ≤ (w.erase a).count x := by
      have h := within x
      rw [List.count_cons] at h
      rw [List.count_erase]
      split <;> split at h <;> simp_all <;> omega
    obtain ⟨rest,perm⟩ := ih (w.erase a) tail
    exact ⟨rest,(List.perm_cons_erase hm).trans (List.Perm.cons a perm)⟩

private theorem pad {sz : Band → Nat} {u : List (Letter sz)} (good : FiveWord sz u)
    (rest : List (Letter sz)) : FiveWord sz (u ++ rest) := by
  refine ⟨fun x => List.mem_append_left rest (good.1 x),?_⟩
  intro f
  obtain ⟨a,b,c,e,ne,h⟩ := good.2 f
  exact ⟨a,b,c++rest,by simp [e,List.append_assoc],ne,h⟩

theorem rearrangement : RearrangementClaim := by
  intro sz pos hs w good
  obtain ⟨u,ok,within⟩ := Companion.capacityUpper sz pos _ (lower sz pos hs w good)
  obtain ⟨rest,perm⟩ := countCompletion u w within
  exact ⟨u ++ rest,pad ok rest,perm⟩

private theorem transferLengths {α : Type} {P Q : List α → Prop} {n : Nat}
    (weaker : ∀ w, Q w → P w) (back : ∀ w, P w → ∃ u, Q u ∧ w.Perm u)
    (old : MinimumLength Q n) : MinimumLength P n := by
  obtain ⟨⟨u,good,eu⟩,lo⟩ := old
  refine ⟨⟨u,weaker u good,eu⟩,?_⟩
  intro w hw
  obtain ⟨v,hv,p⟩ := back w hw
  rw [p.length_eq]
  exact lo v hv

theorem lengths : LengthClaim := by
  intro sz pos hs
  obtain ⟨plain,single⟩ := Companion.weighted sz pos hs
  constructor
  · exact transferLengths (fun _ => weaken) (rearrangement sz pos hs) plain
  · apply transferLengths (fun w h => ⟨weaken h.1,h.2⟩) _ single
    rintro w ⟨good,one⟩
    obtain ⟨v,hv,p⟩ := rearrangement sz pos hs w good
    have hf := (p.filter (fun x => decide (x.1 = .hub))).length_eq
    exact ⟨v,⟨hv,hf.symm.trans one⟩,p⟩

open SanskritBridge in
private theorem labels {m : Matrix} {w : List Sound} (agreement : FiveAgreement m)
    (good : Actual m w) : Word SanskritBridge.sizes (w.map SanskritBridge.asLabel) := by
  constructor
  · intro label
    exact List.mem_map.mpr ⟨asSound label,good.1 _,label_inverse label⟩
  · intro r
    obtain ⟨a,b,c,e,ne,mem⟩ := good.2 r
    refine ⟨a.map asLabel,b.map asLabel,c.map asLabel,by simp [e],by simpa using ne,?_⟩
    intro l
    constructor
    · intro inside
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
      rw [group_asLabel]
      exact (agreement (five r) s).mp ((mem s).mp hs)
    · intro hx
      refine List.mem_map.mpr ⟨asSound l,(mem _).mpr ((agreement _ _).mpr ?_),label_inverse l⟩
      simpa only [group_asSound] using hx

private theorem sanskrit {m : Matrix} (agree : FiveAgreement m) : SanskritClaim m := by
  obtain ⟨fivePlain,fiveOne⟩ := SanskritBridge.fromWeighted agree Companion.weighted
  obtain ⟨threePlain,threeOne⟩ := lengths SanskritBridge.sizes (by intro g; cases g <;> decide) rfl
  have weakenActual {w : List Sound} (hw : CompleteWord w ∧
      ∀ f : Five, Realizes w (m (fiveKey f))) : Actual m w := ⟨hw.1,fun r => hw.2 (five r)⟩
  constructor
  · obtain ⟨u,hu,len⟩ := fivePlain.1
    refine ⟨⟨u,weakenActual hu,len⟩,?_⟩
    intro w hw
    have h : 43 ≤ (w.map SanskritBridge.asLabel).length := threePlain.2 _ (labels agree hw)
    simpa using h
  · obtain ⟨u,⟨hu,one⟩,len⟩ := fiveOne.1
    refine ⟨⟨u,⟨weakenActual hu,one⟩,len⟩,?_⟩
    rintro w ⟨hw,how⟩
    have h : 61 ≤ (w.map SanskritBridge.asLabel).length :=
      threeOne.2 _ ⟨labels agree hw,(SanskritBridge.one_label w).mpr how⟩
    simpa using h

theorem editorial : SanskritClaim Edition.editorial := sanskrit Edition.fiveEditorial
theorem printed : SanskritClaim Edition.printed := sanskrit Edition.fivePrinted

end Panini.Project3.ThreeClass
