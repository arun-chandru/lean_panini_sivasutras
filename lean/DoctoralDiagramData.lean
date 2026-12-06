import DoctoralDiagram
import DoctoralDiagramDataSpec
import CompanionGeometry
import StockBase

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Panini.Project3.DoctoralDiagram

private instance extentsDec {a b : Nat} (t : List (List Nat)) (r : Fin a) (x : Fin b) : Decidable (extentsAt t r x) := by unfold extentsAt; infer_instance

private theorem inside {A R : Type} [DecidableEq A] {inc : R → A → Prop} {w : List A}
    {l h : Nat} {r : R} (atRow : ∀ x, inc r x ↔ ∃ i, l ≤ i ∧ i ≤ h ∧ w[i]? = some x)
    {x : A} {j : Nat} (one : w.count x < 2) (atX : w[j]? = some x) (yes : inc r x) :
    l ≤ j ∧ j ≤ h := by
  obtain ⟨i,lo,hi,e⟩ := (atRow x).mp yes
  have same := Companion.unique_index one e atX
  simpa [same] using And.intro lo hi

private theorem outside {A R : Type} {inc : R → A → Prop} {w : List A}
    {l h : Nat} {r : R} (atRow : ∀ x, inc r x ↔ ∃ i, l ≤ i ∧ i ≤ h ∧ w[i]? = some x)
    {x : A} {j : Nat} (atX : w[j]? = some x) (no : ¬ inc r x) :
    ¬ (l ≤ j ∧ j ≤ h) := fun h => no ((atRow x).mpr ⟨j,h.1,h.2,atX⟩)

/-- The three pairwise extents on three selected objects force a copy, even
when other rows, objects and copies occur in the drawing. -/
theorem triangleCopy {A R : Type} [DecidableEq A] {inc : R → A → Prop} {w : List A}
    (ok : Word inc w) (a b c : A) (ab ac bc : R)
    (pattern : (inc ab a ∧ inc ab b ∧ ¬inc ab c) ∧
      (inc ac a ∧ ¬inc ac b ∧ inc ac c) ∧ (¬inc bc a ∧ inc bc b ∧ inc bc c)) :
    2 ≤ w.count a ∨ 2 ≤ w.count b ∨ 2 ≤ w.count c := by
  by_cases ha : 2 ≤ w.count a
  · exact Or.inl ha
  by_cases hb : 2 ≤ w.count b
  · exact Or.inr (Or.inl hb)
  by_cases hc : 2 ≤ w.count c
  · exact Or.inr (Or.inr hc)
  exfalso
  obtain ⟨covers,l,h,coords⟩ := (correspondence A R inc w).mp ok
  obtain ⟨i,ei⟩ := covers a
  obtain ⟨j,ej⟩ := covers b
  obtain ⟨k,ek⟩ := covers c
  obtain ⟨⟨p1,p2,p3⟩,⟨p4,p5,p6⟩,p7,p8,p9⟩ := pattern
  have aa := inside (coords ab).2.2 (Nat.lt_of_not_ge ha) ei p1
  have ba := inside (coords ab).2.2 (Nat.lt_of_not_ge hb) ej p2
  have ca := outside (coords ab).2.2 ek p3
  have ad := inside (coords ac).2.2 (Nat.lt_of_not_ge ha) ei p4
  have bd := outside (coords ac).2.2 ej p5
  have cd := inside (coords ac).2.2 (Nat.lt_of_not_ge hc) ek p6
  have af := outside (coords bc).2.2 ei p7
  have bf := inside (coords bc).2.2 (Nat.lt_of_not_ge hb) ej p8
  have cf := inside (coords bc).2.2 (Nat.lt_of_not_ge hc) ek p9
  omega

private def planetsWord : List (Fin 9) := [0,1,2,3,8,4,5,6,7]

private theorem planetsWorks : Word planets planetsWord := by
  apply (correspondence _ _ _ _).mpr
  refine ⟨fun x => List.mem_iff_getElem?.mp ((by decide : ∀ v : Fin 9, v ∈ planetsWord) x), ?_⟩
  let l : Fin 7 → Nat := fun r => (([0,7,5,0,4,2,0] : List Nat)[r.val]?).getD 0
  let h : Fin 7 → Nat := fun r => (([4,8,6,3,8,8,1] : List Nat)[r.val]?).getD 0
  have checked : ∀ r : Fin 7, l r ≤ h r ∧ h r < planetsWord.length ∧
      ∀ x : Fin 9, planets r x ↔ ∃ i : Fin 9, l r ≤ i.val ∧ i.val ≤ h r ∧ planetsWord[i.val]? = some x := by decide
  refine ⟨l,h,fun r => ⟨(checked r).1,(checked r).2.1,?_⟩⟩
  intro x
  rw [(checked r).2.2]
  constructor
  · rintro ⟨i,lo,hi,e⟩; exact ⟨i.val,lo,hi,e⟩
  · rintro ⟨i,lo,hi,e⟩
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨⟨i,lt⟩,lo,hi,e⟩

private def waterWord : List (Fin 8) := [2,3,6,7,5,4,0,1,2,3]

private theorem waterWorks : Word water waterWord := by
  apply (correspondence _ _ _ _).mpr
  refine ⟨fun x => List.mem_iff_getElem?.mp ((by decide : ∀ v : Fin 8, v ∈ waterWord) x), ?_⟩
  let l : Fin 9 → Nat := fun r => (([0,4,0,2,2,3,6,7,1] : List Nat)[r.val]?).getD 0
  let h : Fin 9 → Nat := fun r => (([7,8,4,5,2,5,9,9,1] : List Nat)[r.val]?).getD 0
  have checked : ∀ r : Fin 9, l r ≤ h r ∧ h r < waterWord.length ∧
      ∀ x : Fin 8, water r x ↔ ∃ i : Fin 10, l r ≤ i.val ∧ i.val ≤ h r ∧ waterWord[i.val]? = some x := by decide
  refine ⟨l,h,fun r => ⟨(checked r).1,(checked r).2.1,?_⟩⟩
  intro x
  rw [(checked r).2.2]
  constructor
  · rintro ⟨i,lo,hi,e⟩; exact ⟨i.val,lo,hi,e⟩
  · rintro ⟨i,lo,hi,e⟩
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨⟨i,lt⟩,lo,hi,e⟩

private def nestedWord : List (Fin 3) := [0,1,2]

private theorem nestedWorks : Word nested nestedWord := by
  apply (correspondence _ _ _ _).mpr
  refine ⟨fun x => List.mem_iff_getElem?.mp ((by decide : ∀ v : Fin 3, v ∈ nestedWord) x), ?_⟩
  let l : Fin 3 → Nat := fun r => (([0,0,0] : List Nat)[r.val]?).getD 0
  let h : Fin 3 → Nat := fun r => (([0,1,2] : List Nat)[r.val]?).getD 0
  have checked : ∀ r : Fin 3, l r ≤ h r ∧ h r < nestedWord.length ∧
      ∀ x : Fin 3, nested r x ↔ ∃ i : Fin 3, l r ≤ i.val ∧ i.val ≤ h r ∧ nestedWord[i.val]? = some x := by decide
  refine ⟨l,h,fun r => ⟨(checked r).1,(checked r).2.1,?_⟩⟩
  intro x
  rw [(checked r).2.2]
  constructor
  · rintro ⟨i,lo,hi,e⟩; exact ⟨i.val,lo,hi,e⟩
  · rintro ⟨i,lo,hi,e⟩
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨⟨i,lt⟩,lo,hi,e⟩

private def triangleWord : List (Fin 3) := [0,1,2,0]

private theorem triangleWorks : Word triangle triangleWord := by
  apply (correspondence _ _ _ _).mpr
  refine ⟨fun x => List.mem_iff_getElem?.mp ((by decide : ∀ v : Fin 3, v ∈ triangleWord) x), ?_⟩
  let l : Fin 3 → Nat := fun r => (([0,2,1] : List Nat)[r.val]?).getD 0
  let h : Fin 3 → Nat := fun r => (([1,3,2] : List Nat)[r.val]?).getD 0
  have checked : ∀ r : Fin 3, l r ≤ h r ∧ h r < triangleWord.length ∧
      ∀ x : Fin 3, triangle r x ↔ ∃ i : Fin 4, l r ≤ i.val ∧ i.val ≤ h r ∧ triangleWord[i.val]? = some x := by decide
  refine ⟨l,h,fun r => ⟨(checked r).1,(checked r).2.1,?_⟩⟩
  intro x
  rw [(checked r).2.2]
  constructor
  · rintro ⟨i,lo,hi,e⟩; exact ⟨i.val,lo,hi,e⟩
  · rintro ⟨i,lo,hi,e⟩
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨⟨i,lt⟩,lo,hi,e⟩

private theorem tally3 (w : List (Fin 3)) : w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have casesOfA := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a
    rcases casesOfA with rfl | rfl | rfl <;> simp <;> omega

private theorem tally8 (w : List (Fin 8)) : w.count 0 + w.count 1 + w.count 2 + w.count 3 + w.count 4 + w.count 5 + w.count 6 + w.count 7 = w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have casesOfA := (by decide : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) a
    rcases casesOfA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem waterLower (w : List (Fin 8)) (ok : Word water w) : 10 ≤ w.length := by
  have first := triangleCopy ok 0 3 5 6 1 2 (by decide)
  have second := triangleCopy ok 2 4 6 1 2 3 (by decide)
  have total := tally8 w
  have p0 := List.count_pos_iff.mpr (ok.1 0)
  have p1 := List.count_pos_iff.mpr (ok.1 1)
  have p2 := List.count_pos_iff.mpr (ok.1 2)
  have p3 := List.count_pos_iff.mpr (ok.1 3)
  have p4 := List.count_pos_iff.mpr (ok.1 4)
  have p5 := List.count_pos_iff.mpr (ok.1 5)
  have p6 := List.count_pos_iff.mpr (ok.1 6)
  have p7 := List.count_pos_iff.mpr (ok.1 7)
  omega

private theorem triangleLower (w : List (Fin 3)) (ok : Word triangle w) : 4 ≤ w.length := by
  have use := triangleCopy ok 0 1 2 0 1 2 (by decide)
  have total := tally3 w
  have p0 := List.count_pos_iff.mpr (ok.1 0)
  have p1 := List.count_pos_iff.mpr (ok.1 1)
  have p2 := List.count_pos_iff.mpr (ok.1 2)
  omega

theorem registered : RegisteredClaim := by
  refine ⟨⟨⟨_,planetsWorks,rfl⟩,?_⟩,⟨⟨_,waterWorks,rfl⟩,waterLower⟩,
    ⟨⟨_,nestedWorks,rfl⟩,?_⟩,⟨⟨_,triangleWorks,rfl⟩,triangleLower⟩⟩
  · intro w ok
    exact Edition.requiredLength (List.finRange 9) w (by decide) (fun x _ => ok.1 x)
  · intro w ok
    exact Edition.requiredLength (List.finRange 3) w (by decide) (fun x _ => ok.1 x)

theorem planetBudget : PlanetBudgetClaim := by
  intro cap
  have cells : ∀ r x, planets r x ↔ clarifiedPlanets r (planetGroup x) := by
    unfold planets clarifiedPlanets
    decide
  have table : planets = (fun r x => clarifiedPlanets r (planetGroup x)) := by
    funext r x
    exact propext (cells r x)
  rw [table]
  exact clarification _ _ _ planetGroup planetMembers clarifiedPlanets cap
    (by decide) (by decide) (by decide)

end Panini.Project3.DoctoralDiagram
