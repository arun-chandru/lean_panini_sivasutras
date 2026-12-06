import NamedMarkerSpec
import ThreeClassMinimalSpec
import ThreeClassChoiceSpec
import Rule8237Spec
import SetDiagramSpec

/-! Public statements for the second release. No proof module is imported here.
The historical inventory, occurrence readings and input matrices stay pinned to v1. -/
set_option autoImplicit false
namespace Panini.Project3

def NamedWitnessClaim : Prop :=
  ∃ w : List Sound, w.length = 86 ∧ hOccurrences w = 1 ∧
    NamedCovers Edition.editorial [.jhaL, .shaL, .haSh] w ∧
    NamedCovers Edition.printed [.jhaL, .shaL, .haSh] w

def ExtensionClaim : Prop :=
  (PublicationClaim Edition.printed Edition.editorial) ∧
  (NamedMinimumClaim Edition.editorial) ∧
  (NamedMinimumClaim Edition.printed) ∧
  (NamedWitnessClaim) ∧
  (hOccurrences historicalWord = 2 ∧ NamedCovers Edition.editorial [] historicalWord ∧ NamedCovers Edition.printed [] historicalWord) ∧
  (SharedLMinimumClaim Edition.editorial) ∧
  (SharedLMinimumClaim Edition.printed) ∧
  (ThreeClass.CapacityClaim) ∧
  (ThreeClass.RearrangementClaim) ∧
  (ThreeClass.LengthClaim) ∧
  (ThreeClass.SanskritClaim Edition.editorial) ∧
  (ThreeClass.SanskritClaim Edition.printed) ∧
  (ThreeClass.TwoSetClaim) ∧
  (ThreeClass.ProperSubsystemClaim Edition.editorial) ∧
  (ThreeClass.ProperSubsystemClaim Edition.printed) ∧
  (ThreeClass.ChoiceClaim Edition.editorial) ∧
  (ThreeClass.ChoiceClaim Edition.printed) ∧
  (Rule8237.RuleClaim) ∧
  (SetDiagram.EuropeClaim)

end Panini.Project3
