import Edition

/-! Finite reflection for the two concrete source tables. The generated input
    module is read independently of the decoder being checked. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
namespace Panini.Project3.Edition

deriving instance DecidableEq for Sound
deriving instance DecidableEq for Marker
deriving instance DecidableEq for Key

theorem sound_mem (s : Sound) : s ∈ soundTypes := by cases s <;> decide
theorem key_mem (k : Key) : k ∈ keys := by cases k <;> decide

private def decideAll {α : Type} (xs : List α) (cover : ∀ x, x ∈ xs)
    (p : α → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ xs, p x)
    ⟨fun h x => h x (cover x), fun h x _ => h x⟩

instance (p : Sound → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decideAll soundTypes sound_mem p
instance (p : Key → Prop) [DecidablePred p] : Decidable (∀ k, p k) :=
  decideAll keys key_mem p
instance (q : Reading) : Decidable (Valid q) := by unfold Valid; infer_instance
instance (k : Key) (s : Sound) : Decidable (decoded k s) := by unfold decoded; infer_instance
instance (k : Key) (s : Sound) : Decidable (editorial k s) := by unfold editorial; infer_instance
instance (k : Key) (s : Sound) : Decidable (printed k s) := by unfold printed; infer_instance
instance (s : Sound) : Decidable (fiveExtra s) := by unfold fiveExtra; infer_instance

theorem sourceAgreement : SourceAgreement editorial := by
  constructor
  · intro k
    cases k <;> decide
  · intro k
    cases k <;> decide

theorem figureAgreement : FigureAgreement printed editorial := by
  constructor
  · decide
  · intro k
    cases k <;> decide

theorem fiveEditorial : FiveAgreement editorial := by
  intro f
  cases f <;> decide

theorem fivePrinted : FiveAgreement printed := by
  intro f
  cases f <;> decide

end Panini.Project3.Edition
