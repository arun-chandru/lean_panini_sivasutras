import SetDiagramSpec
import CompanionGeometry

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Panini.Project3.SetDiagram

private theorem memberInside {w : List Country} {row : Country → Prop} {l r i : Nat} {x : Country}
    (h : ∀ a, row a ↔ ∃ j, l ≤ j ∧ j < r ∧ w[j]? = some a)
    (one : w.count x < 2) (atX : w[i]? = some x) (mem : row x) : l ≤ i ∧ i < r := by
  obtain ⟨j, lo, hi, e⟩ := (h x).mp mem
  have same := Companion.unique_index one e atX
  simpa [same] using And.intro lo hi

private theorem memberOutside {w : List Country} {row : Country → Prop} {l r i : Nat} {x : Country}
    (h : ∀ a, row a ↔ ∃ j, l ≤ j ∧ j < r ∧ w[j]? = some a)
    (atX : w[i]? = some x) (no : ¬ row x) : ¬ (l ≤ i ∧ i < r) :=
  fun inside => no ((h x).mpr ⟨i,inside.1,inside.2,atX⟩)

private theorem triangleBcn {w : List Country} (hw : Layout w)
    (s0 : w.count .bulgaria < 2)
    (s1 : w.count .croatia < 2)
    (s2 : w.count .norway < 2) : False := by
  obtain ⟨l0, r0, h0⟩ := RepairProof.realizes_positions (hw.2 .eea)
  obtain ⟨l2, r2, h2⟩ := RepairProof.realizes_positions (hw.2 .union)
  obtain ⟨l4, r4, h4⟩ := RepairProof.realizes_positions (hw.2 .schengen)
  obtain ⟨p0, e0⟩ := List.mem_iff_getElem?.mp (hw.1 .bulgaria)
  obtain ⟨p1, e1⟩ := List.mem_iff_getElem?.mp (hw.1 .croatia)
  obtain ⟨p4, e4⟩ := List.mem_iff_getElem?.mp (hw.1 .norway)
  have q00 := memberInside h0 s0 e0 (by decide)
  have q01 := memberOutside h0 e1 (by decide)
  have q04 := memberInside h0 s2 e4 (by decide)
  have q20 := memberInside h2 s0 e0 (by decide)
  have q21 := memberInside h2 s1 e1 (by decide)
  have q24 := memberOutside h2 e4 (by decide)
  have q40 := memberOutside h4 e0 (by decide)
  have q41 := memberInside h4 s1 e1 (by decide)
  have q44 := memberInside h4 s2 e4 (by decide)
  omega

private theorem triangleCis {w : List Country} (hw : Layout w)
    (s0 : w.count .croatia < 2)
    (s1 : w.count .ireland < 2)
    (s2 : w.count .sweden < 2) : False := by
  obtain ⟨l0, r0, h0⟩ := RepairProof.realizes_positions (hw.2 .eea)
  obtain ⟨l3, r3, h3⟩ := RepairProof.realizes_positions (hw.2 .euro)
  obtain ⟨l4, r4, h4⟩ := RepairProof.realizes_positions (hw.2 .schengen)
  obtain ⟨p1, e1⟩ := List.mem_iff_getElem?.mp (hw.1 .croatia)
  obtain ⟨p3, e3⟩ := List.mem_iff_getElem?.mp (hw.1 .ireland)
  obtain ⟨p5, e5⟩ := List.mem_iff_getElem?.mp (hw.1 .sweden)
  have q01 := memberOutside h0 e1 (by decide)
  have q03 := memberInside h0 s1 e3 (by decide)
  have q05 := memberInside h0 s2 e5 (by decide)
  have q31 := memberInside h3 s0 e1 (by decide)
  have q33 := memberInside h3 s1 e3 (by decide)
  have q35 := memberOutside h3 e5 (by decide)
  have q41 := memberInside h4 s0 e1 (by decide)
  have q43 := memberOutside h4 e3 (by decide)
  have q45 := memberInside h4 s2 e5 (by decide)
  omega

private theorem middleGermany {w : List Country} (hw : Layout w)
    (s0 : w.count .bulgaria < 2)
    (s1 : w.count .germany < 2)
    (s2 : w.count .norway < 2) : False := by
  obtain ⟨l0, r0, h0⟩ := RepairProof.realizes_positions (hw.2 .eea)
  obtain ⟨l2, r2, h2⟩ := RepairProof.realizes_positions (hw.2 .union)
  obtain ⟨l3, r3, h3⟩ := RepairProof.realizes_positions (hw.2 .euro)
  obtain ⟨l4, r4, h4⟩ := RepairProof.realizes_positions (hw.2 .schengen)
  obtain ⟨p0, e0⟩ := List.mem_iff_getElem?.mp (hw.1 .bulgaria)
  obtain ⟨p2, e2⟩ := List.mem_iff_getElem?.mp (hw.1 .germany)
  obtain ⟨p4, e4⟩ := List.mem_iff_getElem?.mp (hw.1 .norway)
  obtain ⟨p1, p1l, p1r, e1⟩ := (h3 .croatia).mp (by decide)
  have q00 := memberInside h0 s0 e0 (by decide)
  have q04 := memberInside h0 s2 e4 (by decide)
  have q01 := memberOutside h0 e1 (by decide)
  have q20 := memberInside h2 s0 e0 (by decide)
  have q22 := memberInside h2 s1 e2 (by decide)
  have q24 := memberOutside h2 e4 (by decide)
  have q44 := memberInside h4 s2 e4 (by decide)
  have q42 := memberInside h4 s1 e2 (by decide)
  have q40 := memberOutside h4 e0 (by decide)
  have q32 := memberInside h3 s1 e2 (by decide)
  have q30 := memberOutside h3 e0 (by decide)
  have q34 := memberOutside h3 e4 (by decide)
  omega

private theorem total (w : List Country) : w.count .bulgaria + w.count .croatia + w.count .germany + w.count .ireland + w.count .norway + w.count .sweden + w.count .switzerland = w.length := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp <;> omega

private theorem lower (w : List Country) (hw : Layout w) : 9 ≤ w.length := by
  have h1 : 2 ≤ w.count .bulgaria ∨ 2 ≤ w.count .croatia ∨ 2 ≤ w.count .norway := by
    by_cases ha : 2 ≤ w.count .bulgaria
    · exact Or.inl ha
    by_cases hb : 2 ≤ w.count .croatia
    · exact Or.inr (Or.inl hb)
    apply Or.inr ∘ Or.inr
    apply Classical.byContradiction
    intro hc
    exact triangleBcn hw (by omega) (by omega) (by omega)
  have h2 : 2 ≤ w.count .croatia ∨ 2 ≤ w.count .ireland ∨ 2 ≤ w.count .sweden := by
    by_cases ha : 2 ≤ w.count .croatia
    · exact Or.inl ha
    by_cases hb : 2 ≤ w.count .ireland
    · exact Or.inr (Or.inl hb)
    apply Or.inr ∘ Or.inr
    apply Classical.byContradiction
    intro hc
    exact triangleCis hw (by omega) (by omega) (by omega)
  have h3 : 2 ≤ w.count .bulgaria ∨ 2 ≤ w.count .germany ∨ 2 ≤ w.count .norway := by
    by_cases ha : 2 ≤ w.count .bulgaria
    · exact Or.inl ha
    by_cases hb : 2 ≤ w.count .germany
    · exact Or.inr (Or.inl hb)
    apply Or.inr ∘ Or.inr
    apply Classical.byContradiction
    intro hc
    exact middleGermany hw (by omega) (by omega) (by omega)
  have size := total w
  have n0 := List.count_pos_iff.mpr (hw.1 .bulgaria)
  have n1 := List.count_pos_iff.mpr (hw.1 .croatia)
  have n2 := List.count_pos_iff.mpr (hw.1 .germany)
  have n3 := List.count_pos_iff.mpr (hw.1 .ireland)
  have n4 := List.count_pos_iff.mpr (hw.1 .norway)
  have n5 := List.count_pos_iff.mpr (hw.1 .sweden)
  have n6 := List.count_pos_iff.mpr (hw.1 .switzerland)
  omega

private theorem slice (w : List Country) (t : Country → Prop) (off len : Nat)
    (ne : (w.drop off).take len ≠ [])
    (eq : ∀ x, x ∈ (w.drop off).take len ↔ t x) : Realizes w t := by
  refine ⟨w.take off, (w.drop off).take len, (w.drop off).drop len, ?_, ne, eq⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

private def w0 : List Country := [.croatia, .germany, .ireland, .bulgaria, .germany, .sweden, .norway, .switzerland, .croatia]

private theorem layout0 : Layout w0 := by
  constructor
  · intro x; cases x <;> decide
  · intro b
    cases b with
    | eea => exact slice _ _ 1 6 (by decide) (by intro x; cases x <;> decide)
    | efta => exact slice _ _ 6 2 (by decide) (by intro x; cases x <;> decide)
    | union => exact slice _ _ 0 6 (by decide) (by intro x; cases x <;> decide)
    | euro => exact slice _ _ 0 3 (by decide) (by intro x; cases x <;> decide)
    | schengen => exact slice _ _ 4 5 (by decide) (by intro x; cases x <;> decide)

private def w1 : List Country := [.norway, .bulgaria, .sweden, .ireland, .germany, .croatia, .norway, .switzerland, .sweden]

private theorem layout1 : Layout w1 := by
  constructor
  · intro x; cases x <;> decide
  · intro b
    cases b with
    | eea => exact slice _ _ 0 5 (by decide) (by intro x; cases x <;> decide)
    | efta => exact slice _ _ 6 2 (by decide) (by intro x; cases x <;> decide)
    | union => exact slice _ _ 1 5 (by decide) (by intro x; cases x <;> decide)
    | euro => exact slice _ _ 3 3 (by decide) (by intro x; cases x <;> decide)
    | schengen => exact slice _ _ 4 5 (by decide) (by intro x; cases x <;> decide)

/-- Exact labelled-point repair cost of the published seven-object context.
The original one-point-per-object model cannot accommodate all five extents. -/
theorem europe : EuropeClaim :=
  ⟨⟨⟨w0,layout0,by decide⟩,lower⟩,
   ⟨w0,layout0,by decide,by decide,by decide⟩,
   ⟨w1,layout1,by decide,by decide,by decide⟩⟩

end Panini.Project3.SetDiagram
