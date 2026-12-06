import ThreeClassSpec

set_option autoImplicit false
namespace Panini.Project3.ThreeClass

def Chosen (a b c r : Five) : Prop := r = a ∨ r = b ∨ r = c

def IsCore (a b c : Five) : Prop :=
  ∀ r : Five, Chosen a b c r ↔ r = .aSh ∨ r = .jhaL ∨ r = .yaY

def ChoiceWord (m : Matrix) (a b c : Five) (w : List Sound) : Prop :=
  CompleteWord w ∧ ∀ r, Chosen a b c r → Realizes w (m (fiveKey r))

/-- Among all unordered triples of distinct rows from the original five, precisely
aŚ, jhaL and yaY have the joint 43/61 minima. Each remaining triple has a
constructive counter-witness for the 61-position single-h lower bound. -/
def ChoiceClaim (m : Matrix) : Prop :=
  ∀ a b c : Five, a ≠ b → a ≠ c → b ≠ c →
    (((MinimumLength (ChoiceWord m a b c) 43 ∧
       MinimumLength (fun w => ChoiceWord m a b c w ∧ hOccurrences w = 1) 61) ↔
       IsCore a b c) ∧
     (¬ IsCore a b c → ∃ w, ChoiceWord m a b c w ∧ hOccurrences w = 1 ∧ w.length < 61))

end Panini.Project3.ThreeClass
