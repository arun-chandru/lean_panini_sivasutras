import DoctoralDiagramSpec
import Init.Data.List.Lemmas

set_option autoImplicit false
namespace Panini.Project3.DoctoralDiagram

private theorem halfOpen {A : Type} {w : List A} {row : A → Prop} :
    Realizes w row ↔ ∃ l h : Nat, l < h ∧ h ≤ w.length ∧
      ∀ x, row x ↔ ∃ i, l ≤ i ∧ i < h ∧ w[i]? = some x := by
  constructor
  · rintro ⟨a,b,c,rfl,ne,eq⟩
    have pos := List.length_pos_iff.mpr ne
    refine ⟨a.length,a.length+b.length,by omega,by simp,?_⟩
    have slot {i : Nat} (lo : a.length ≤ i) (hi : i < a.length+b.length) :
        (a ++ b ++ c)[i]? = b[i-a.length]? := by
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_append_right lo]
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((eq x).mpr hx)
      have lt := (List.getElem?_eq_some_iff.mp hi).choose
      refine ⟨a.length+i,by omega,by omega,?_⟩
      rw [slot (by omega) (by omega)]
      simpa using hi
    · rintro ⟨i,lo,hi,e⟩
      exact (eq x).mp (List.mem_iff_getElem?.mpr ⟨i-a.length,(slot lo hi).symm.trans e⟩)
  · rintro ⟨l,h,lt,bound,eq⟩
    let b := (w.drop l).take (h-l)
    have blen : b.length = h-l := by simp [b]; omega
    refine ⟨w.take l,b,(w.drop l).drop (h-l),?_,?_,?_⟩
    · dsimp only [b]
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    · intro empty
      rw [empty] at blen
      simp at blen
      omega
    · intro x
      rw [eq x]
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
        have lj := (List.getElem?_eq_some_iff.mp hj).choose
        rw [blen] at lj
        refine ⟨l+j,by omega,by omega,?_⟩
        simpa [b, List.getElem?_take,lj,List.getElem?_drop] using hj
      · rintro ⟨i,lo,hi,ei⟩
        apply List.mem_iff_getElem?.mpr
        refine ⟨i-l,?_⟩
        have t : i-l < h-l := by omega
        simpa [b,List.getElem?_take,t,List.getElem?_drop,Nat.add_sub_of_le lo] using ei

theorem correspondence : CorrespondenceClaim := by
  intro A R inc w
  constructor
  · rintro ⟨all,rows⟩
    refine ⟨fun x => List.mem_iff_getElem?.mp (all x),?_⟩
    classical
    have pick (r : R) := halfOpen.mp (rows r)
    let lo (r : R) := (pick r).choose
    let hi (r : R) := (pick r).choose_spec.choose
    refine ⟨lo,fun r => hi r-1,?_⟩
    intro r
    obtain ⟨lt,bound,eq⟩ := (pick r).choose_spec.choose_spec
    change lo r < hi r at lt
    change hi r ≤ w.length at bound
    change ∀ x, inc r x ↔ ∃ i, lo r ≤ i ∧ i < hi r ∧ w[i]? = some x at eq
    dsimp only
    refine ⟨by omega,by omega,?_⟩
    intro x
    rw [eq x]
    constructor <;> rintro ⟨i,a,b,d⟩ <;> exact ⟨i,a,by omega,d⟩
  · rintro ⟨all,l,h,rules⟩
    refine ⟨fun x => List.mem_iff_getElem?.mpr (all x),?_⟩
    intro r
    obtain ⟨le,bound,eq⟩ := rules r
    apply halfOpen.mpr
    refine ⟨l r,h r + 1,by omega,by omega,?_⟩
    intro x
    rw [eq x]
    constructor <;> rintro ⟨i,a,b,d⟩ <;> exact ⟨i,a,by omega,d⟩

private theorem leastOn {A : Type} (cost : A → Nat) (xs : List A) (ne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, cost x ≤ cost y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases emp : xs = []
    · subst xs
      exact ⟨a,by simp,by simp⟩
    obtain ⟨b,bmem,minb⟩ := ih emp
    by_cases low : cost a ≤ cost b
    · refine ⟨a,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact Nat.le_refl _
      · exact Nat.le_trans low (minb y tail)
    · refine ⟨b,by simp [bmem],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | tail
      · omega
      · exact minb y tail

private theorem transform {A B : Type} {w : List A} (f : List A → List B)
    (hom : ∀ u v, f (u++v) = f u ++ f v) {p : A → Prop} {q : B → Prop}
    (nonempty : ∀ b, b ≠ [] → (∀ x, x ∈ b ↔ p x) → f b ≠ [])
    (sound : ∀ b, (∀ x, x ∈ b ↔ p x) → ∀ g, g ∈ f b ↔ q g)
    (valid : Realizes w p) : Realizes (f w) q := by
  obtain ⟨l,b,r,rfl,ne,hb⟩ := valid
  exact ⟨f l,f b,f r,by rw [hom,hom],nonempty b ne hb,sound b hb⟩

theorem clarification : ClarificationClaim := by
  classical
  intro A G R decA decG group members inc cap hn hd partition
  let choose (g : G) := (leastOn cap (members g) (hn g)).choose
  have inGroup (g : G) : group (choose g) = g :=
    (partition g _).mp (leastOn cap (members g) (hn g)).choose_spec.1
  have small (x : A) : cap (choose (group x)) ≤ cap x :=
    (leastOn cap (members (group x)) (hn _)).choose_spec.2 x ((partition _ x).mpr rfl)
  let keep (x : A) : Option G := if x = choose (group x) then some (group x) else none
  have retained (x : A) (g : G) : keep x = some g ↔ x = choose g := by
    constructor
    · intro h
      by_cases eq : x = choose (group x)
      · have gi : group x = g := by
          change (if x = choose (group x) then some (group x) else none) = some g at h
          rw [ite_eq_left eq] at h
          exact Option.some.inj h
        simpa [gi] using eq
      · simp [keep,eq] at h
    · rintro rfl
      simp [keep,inGroup]
  let project (w : List A) := w.filterMap keep
  have projectMem (w : List A) (g : G) : g ∈ project w ↔ choose g ∈ w := by
    constructor
    · intro m
      obtain ⟨x,xmem,e⟩ := List.mem_filterMap.mp m
      rwa [(retained x g).mp e] at xmem
    · intro m
      exact List.mem_filterMap.mpr ⟨_,m,(retained _ _).mpr rfl⟩
  have projectCount (w : List A) (g : G) : (project w).count g = w.count (choose g) := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      by_cases same : x = choose g
      · have hx := (retained x g).mpr same
        change (List.filterMap keep (x :: w)).count g = _
        rw [List.filterMap_cons,hx]
        simp only [List.count_cons,beq_self_eq_true,ite_true]
        rw [show (x == choose g) = true from beq_iff_eq.mpr same, ite_eq_left rfl, ← ih]
      · cases hx : keep x with
        | none => simpa [project,List.filterMap_cons,hx,List.count_cons,same] using ih
        | some y =>
          have yg : y ≠ g := by intro eq; subst y; exact same ((retained x g).mp hx)
          simpa [project,List.filterMap_cons,hx,List.count_cons,same,yg] using ih
  let expand (w : List G) := w.flatMap members
  have expandMem (w : List G) (x : A) : x ∈ expand w ↔ group x ∈ w := by
    simp only [expand,List.mem_flatMap,partition]
    constructor
    · rintro ⟨g,hm,eq⟩
      simpa [eq] using hm
    · intro h; exact ⟨_,h,rfl⟩
  have memberCount (g : G) (x : A) : (members g).count x = if group x = g then 1 else 0 := by
    simp only [(hd g).count,partition]
  have expandCount (w : List G) (x : A) : (expand w).count x = w.count (group x) := by
    induction w with
    | nil => rfl
    | cons g w ih =>
      change ((members g) ++ expand w).count x = _
      rw [List.count_append,memberCount,ih,List.count_cons]
      by_cases he : g = group x <;> simp [he,Ne.symm,Nat.add_comm]
  constructor
  · rintro ⟨w,⟨all,rows⟩,fit⟩
    refine ⟨project w,⟨fun g => (projectMem w g).mpr (all _),?_⟩,?_⟩
    · intro r
      apply transform project (fun u v => List.filterMap_append) _ _ (rows r)
      · intro b ne hb
        obtain ⟨x,xmem⟩ := List.exists_mem_of_ne_nil _ ne
        have has := (hb x).mp xmem
        have kept : group x ∈ project b := (projectMem b _).mpr ((hb _).mpr (by simpa [inGroup] using has))
        intro empty; simp [empty] at kept
      · intro b hb g
        rw [projectMem,hb]
        change inc r (group (choose g)) ↔ inc r g
        rw [inGroup]
    · intro x
      rw [projectCount]
      exact Nat.le_trans (fit _) (small x)
  · rintro ⟨w,⟨all,rows⟩,fit⟩
    refine ⟨expand w,⟨fun x => (expandMem w x).mpr (all _),?_⟩,?_⟩
    · intro r
      apply transform expand (fun u v => List.flatMap_append) _ _ (rows r)
      · intro b ne hb
        obtain ⟨g,gm⟩ := List.exists_mem_of_ne_nil _ ne
        have has := (expandMem b (choose g)).mpr (by simpa [inGroup] using gm)
        intro empty; simp [empty] at has
      · intro b hb x
        rw [expandMem,hb]
    · intro x
      rw [expandCount]
      exact fit x

end Panini.Project3.DoctoralDiagram
