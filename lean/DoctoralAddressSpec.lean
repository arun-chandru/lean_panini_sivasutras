import DoctoralMarkerSpec
set_option autoImplicit false
namespace Panini.Project3.AllMarkers

def Bare (n : Spelling) := (n.initial, n.terminal)
def Tagged (n : Spelling) := (n.initial, n.terminal, n.later)

/-- The only collision among the 41 regular rows is the early/late aṆ pair.
One binary context distinction separates the keys; no bare-spelling decoder can
give all their memberships. Claim is separately instantiated on each transcription. -/
def AddressClaim (names : Key → Spelling) (m : Matrix) : Prop :=
  (∀ i j : Key, Bare (names i) = Bare (names j) ↔
      i = j ∨ (i = .aNFirst ∧ j = .aNSecond) ∨ (i = .aNSecond ∧ j = .aNFirst)) ∧
  (∀ i j : Key, Tagged (names i) = Tagged (names j) ↔ i = j) ∧
  (¬ ∃ decode : Sound × Marker → Sound → Prop, ∀ k s, decode (Bare (names k)) s ↔ m k s)

def MixedMinimumClaim : Prop :=
  (∀ l xs, Fits l sourceName Edition.printed xs → 5 ≤ xs.length) ∧
  Fits wordSource sourceName Edition.printed (.row28 :: damaged)

/-- The final line is nonempty, and at most four omissions leave every sound
required in a strictly earlier line. With exactly one h, a different sound
must consequently be repeated. The optimum is attained in 43 positions. -/
def LengthClaim (names : Key → Spelling) (m : Matrix) : Prop :=
  (∀ l xs, Fits l names m xs → xs.length ≤ 4 →
    CompleteWord (l.word.take (l.finish 12)) ∧ 43 ≤ l.word.length ∧
    ∃ x : Sound, x ≠ .h ∧ 2 ≤ ((l.word.map soundId).count (soundId x))) ∧
  ∃ l, Fits l names m damaged ∧ l.word.length = 43

end Panini.Project3.AllMarkers
