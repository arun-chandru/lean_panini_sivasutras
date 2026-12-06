import ExtensionSpec
import Assembly
import NamedMarker
import NamedInitialControls
import ThreeClassProof
import ThreeClassMinimal
import ThreeClassChoice
import Rule8237
import SetDiagram

set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.ExtensionAssembly

theorem commonWitness : NamedWitnessClaim :=
  ⟨NamedInitial.witness, NamedInitial.witnessSize.1, NamedInitial.witnessSize.2,
    NamedInitial.editorialWitness, NamedInitial.printedWitness⟩

theorem publication : ExtensionClaim :=
  ⟨Assembly.publication,
   NamedInitial.editorialMinimum,
   NamedInitial.printedMinimum,
   ExtensionAssembly.commonWitness,
   NamedInitialControls.historicalStarts,
   NamedMarker.editorialMinimum,
   NamedMarker.printedMinimum,
   ThreeClass.capacity,
   ThreeClass.rearrangement,
   ThreeClass.lengths,
   ThreeClass.editorial,
   ThreeClass.printed,
   ThreeClass.twoSets,
   ThreeClass.editorialProper,
   ThreeClass.printedProper,
   ThreeClass.choiceEditorial,
   ThreeClass.choicePrinted,
   Rule8237.checked,
   SetDiagram.europe⟩

end Panini.Project3.ExtensionAssembly
