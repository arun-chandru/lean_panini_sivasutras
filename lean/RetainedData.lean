import WeakStart

set_option autoImplicit false
set_option warningAsError true

namespace Panini.Project3.AllMarkers

/-- The decoder reads just these three pieces of data from each retained row. -/
def AgreeOnRetained (leftNames rightNames : Key → Spelling)
    (leftRows rightRows : Matrix) (omissions : List Key) : Prop :=
  ∀ k, k ∉ omissions →
    (leftNames k).initial = (rightNames k).initial ∧
    slot (leftNames k) = slot (rightNames k) ∧
    ∀ s, leftRows k s ↔ rightRows k s

/-- The first-occurrence decoder has the same truth value on each fixed layout. -/
theorem fits_iff_of_retained_data {l : Layout} {n n' : Key → Spelling}
    {m m' : Matrix} {xs : List Key} (agree : AgreeOnRetained n n' m m' xs) :
    Fits l n m xs ↔ Fits l n' m' xs := by
  have row (k : Key) (hk : k ∉ xs) : RowOK l (n k) (m k) ↔ RowOK l (n' k) (m' k) := by
    obtain ⟨hi, he, hm⟩ := agree k hk
    have cells : m k = m' k := funext (fun s => propext (hm s))
    simp only [RowOK, block, start, hi, he, cells]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, fun k hk => (row k hk).mp (h.2.2.2 k hk)⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, fun k hk => (row k hk).mpr (h.2.2.2 k hk)⟩

/-- The same retained data suffice when each row may choose any matching start. -/
theorem reviewFits_iff_of_retained_data {l : Layout} {n n' : Key → Spelling}
    {m m' : Matrix} {xs : List Key} (agree : AgreeOnRetained n n' m m' xs) :
    ReviewFits l n m xs ↔ ReviewFits l n' m' xs := by
  have row (k : Key) (hk : k ∉ xs) :
      EndsAt l.word (n k).initial (m k) (l.finish (slot (n k))) ↔
      EndsAt l.word (n' k).initial (m' k) (l.finish (slot (n' k))) := by
    obtain ⟨hi, he, hm⟩ := agree k hk
    have cells : m k = m' k := funext (fun s => propext (hm s))
    rw [hi, he, cells]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, fun k hk => (row k hk).mp (h.2.2.2 k hk)⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, fun k hk => (row k hk).mpr (h.2.2.2 k hk)⟩

#print axioms fits_iff_of_retained_data
#print axioms reviewFits_iff_of_retained_data

end Panini.Project3.AllMarkers
