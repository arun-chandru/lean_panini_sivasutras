import Spec
import Lean.Elab.Tactic.Omega

/-! Three prescribed intervals with distinct private sounds cannot share
    the only occurrence of their common sound h. Indices are zero-based
    with an exclusive upper bound. -/
set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.RepairProof
open Panini.Project3

private theorem hCount_mono (s : Sound) (w : List Sound) :
    hOccurrences w ≤ hOccurrences (s :: w) := by
  cases s <;> simp [hOccurrences]

private theorem hCount_cons (w : List Sound) :
    hOccurrences (.h :: w) = hOccurrences w + 1 := by
  simp [hOccurrences]

private theorem hAt_pos {w : List Sound} {i : Nat} (p : w[i]? = some .h) :
    0 < hOccurrences w := by
  induction w generalizing i with
  | nil => simp at p
  | cons first w ih =>
    cases i with
    | zero =>
      have ha : first = .h := by simpa using p
      subst first
      rw [hCount_cons]
      omega
    | succ i =>
      have next : w[i]? = some .h := by simpa using p
      exact Nat.lt_of_lt_of_le (ih next) (hCount_mono first w)

theorem eq_index_of_only_h {w : List Sound} {i j : Nat}
    (hc : hOccurrences w ≤ 1) (hi : w[i]? = some .h) (hj : w[j]? = some .h) : i = j := by
  induction w generalizing i j with
  | nil => simp at hi
  | cons first w ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have ha : first = .h := by simpa using hi
        subst first
        rw [hCount_cons] at hc
        have hp := hAt_pos (w := w) (i := j) (by simpa using hj)
        omega
    | succ i =>
      cases j with
      | zero =>
        have ha : first = .h := by simpa using hj
        subst first
        rw [hCount_cons] at hc
        have hp := hAt_pos (w := w) (i := i) (by simpa using hi)
        omega
      | succ j =>
        exact congrArg Nat.succ (ih (Nat.le_trans (hCount_mono first w) hc)
          (by simpa using hi) (by simpa using hj))

theorem realizes_positions {α : Type} {w : List α} {target : α → Prop}
    (r : Realizes w target) :
    ∃ lo stop : Nat, ∀ x, target x ↔ ∃ i, lo ≤ i ∧ i < stop ∧ w[i]? = some x := by
  rcases r with ⟨left, block, right, rfl, _, decode⟩
  refine ⟨left.length, left.length + block.length, ?_⟩
  have slot (i : Nat) (first : left.length ≤ i) (second : i < left.length + block.length) :
      (left ++ block ++ right)[i]? = block[i-left.length]? := by
    rw [List.getElem?_append_left (by simpa using second), List.getElem?_append_right first]
  intro x
  constructor
  · intro tx
    obtain ⟨i, ei⟩ := List.mem_iff_getElem?.mp ((decode x).mpr tx)
    have li := (List.getElem?_eq_some_iff.mp ei).choose
    refine ⟨left.length+i, by omega, by omega, ?_⟩
    rw [slot _ (by omega) (by omega)]
    simpa using ei
  · rintro ⟨i, first, second, eq⟩
    exact (decode x).mp (List.mem_iff_getElem?.mpr ⟨i-left.length, (slot i first second).symm.trans eq⟩)

private theorem private_position {w : List Sound} {x : Sound} {first second third : Sound → Prop}
    {al ar bl br cl cr : Nat}
    (aa : ∀ sound, first sound ↔ ∃ i, al ≤ i ∧ i < ar ∧ w[i]? = some sound)
    (bb : ∀ sound, second sound ↔ ∃ i, bl ≤ i ∧ i < br ∧ w[i]? = some sound)
    (cc : ∀ sound, third sound ↔ ∃ i, cl ≤ i ∧ i < cr ∧ w[i]? = some sound)
    (f : first x ∧ ¬second x ∧ ¬third x) :
    ∃ i, (al ≤ i ∧ i < ar) ∧ ¬(bl ≤ i ∧ i < br) ∧ ¬(cl ≤ i ∧ i < cr) := by
  obtain ⟨i, lo, hi, atX⟩ := (aa x).mp f.1
  exact ⟨i, ⟨lo, hi⟩, fun h => f.2.1 ((bb x).mpr ⟨i,h.1,h.2,atX⟩),
    fun h => f.2.2 ((cc x).mpr ⟨i,h.1,h.2,atX⟩)⟩

theorem three_private_impossible {w : List Sound} {first second third : Sound → Prop}
    (hc : hOccurrences w = 1)
    (ra : Realizes w first) (rb : Realizes w second) (rc : Realizes w third)
    (hub : first .h ∧ second .h ∧ third .h)
    {x privateB z : Sound}
    (px : first x ∧ ¬second x ∧ ¬third x)
    (py : second privateB ∧ ¬first privateB ∧ ¬third privateB)
    (pz : third z ∧ ¬first z ∧ ¬second z) : False := by
  obtain ⟨al, ar, aa⟩ := realizes_positions ra
  obtain ⟨bl, br, bb⟩ := realizes_positions rb
  obtain ⟨cl, cr, cc⟩ := realizes_positions rc
  obtain ⟨i, ia, ja, ai⟩ := (aa .h).mp hub.1
  obtain ⟨j, ib, jb, bj⟩ := (bb .h).mp hub.2.1
  obtain ⟨k, ic, jc, ck⟩ := (cc .h).mp hub.2.2
  have hj := eq_index_of_only_h (by omega : hOccurrences w ≤ 1) ai bj
  have hk := eq_index_of_only_h (by omega : hOccurrences w ≤ 1) ai ck
  obtain ⟨u, au, bu, cu⟩ := private_position aa bb cc px
  obtain ⟨v, bv, av, cv⟩ := private_position bb aa cc py
  obtain ⟨sound, ct, at', bt⟩ := private_position cc aa bb pz
  omega

end Panini.Project3.RepairProof
