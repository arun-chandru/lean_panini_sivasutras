import CompanionGeometry
import CompanionUpper
namespace Panini.Project3.Companion

private theorem liftCapacity {sz : Band → Nat} {w : List (Letter sz)}
    {cap : Letter sz → Nat} {twice : List Band}
    (within : ∀ x, w.count x ≤ cap x)
    (lo : AtLeastOneMore (fun x => w.count x) twice) : AtLeastOneMore cap twice :=
  fun x => Nat.le_trans (lo x) (within x)

/-- The three sufficient words and the universal geometric lower bound meet
    component by component, even when individual sound types have unequal caps. -/
theorem capacity : CapacityClaim := by
  intro sz positive hubSize cap
  constructor
  · rintro ⟨w, hw, within⟩
    rcases geometryLower sz positive hubSize w hw with hub | middle | last
    · exact .inl (liftCapacity within hub)
    · exact .inr (.inl (liftCapacity within middle))
    · exact .inr (.inr (liftCapacity within last))
  · exact capacityUpper sz positive cap

end Panini.Project3.Companion
