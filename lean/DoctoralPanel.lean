import DoctoralPanelSpec
import Rule8237

set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Panini.Project3.DoctoralPanel
open Edition

private def TableFacts (m : Matrix) : Prop :=
  ∀ s, (m .eC s ↔ ordinaryEc s = true) ∧ (m .eNg s ↔ ordinaryEng s = true) ∧
    (m .aC s ↔ vowelB s = true)

private theorem editorialFacts : TableFacts editorial := by intro s; cases s <;> decide
private theorem printedFacts : TableFacts printed := by intro s; cases s <;> decide

theorem sourceOrder : SourceOrderClaim := by
  refine ⟨rfl, ?_⟩
  rintro m (rfl | rfl)
  · exact editorialFacts
  · exact printedFacts

private theorem short (r : Right) : isShortA r = true ↔ r = .base .a := by
  cases r with
  | longA => simp [isShortA]
  | base s => cases s <;> simp [isShortA]

private theorem general {m : Matrix} (facts : TableFacts m) (w : Window) :
    General m w ↔ ordinary? w = true := by
  simp [General, ordinary?, (facts w.left).1, (facts (rightBase w.right)).2.2, and_assoc]

private theorem special {m : Matrix} (facts : TableFacts m) (w : Window) :
    Special m w ↔ exception? w = true := by
  simp [Special, exception?, (facts w.left).2.1, short, and_assoc]

private theorem specialIsGeneral {w : Window} (h : exception? w = true) : ordinary? w = true := by
  simp [exception?, Bool.and_eq_true, short] at h
  have he : ordinaryEc w.left = true := by
    have hl := h.1.2
    cases e : w.left <;> simp_all [ordinaryEng,ordinaryEc,slot?]
  simp [ordinary?, h.1.1.1, he, h.2, rightBase, vowelB, bandOf]

private theorem schedule {m : Matrix} (facts : TableFacts m) : ScheduleClaim m := by
  constructor
  · intro order w a
    by_cases sp : exception? w = true
    · have hs := (special facts w).mpr sp
      cases a <;> simp [Applies, hs, predicted, sp]
    · have hs : ¬ Special m w := fun h => sp ((special facts w).mp h)
      by_cases gn : ordinary? w = true
      · have hg := (general facts w).mpr gn
        have valid : (slot? w.left).isSome = true := by
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gn).1).2
        cases chosen : slot? w.left with
        | none => simp [chosen] at valid
        | some i => cases a <;> simp [Applies, hs, hg, predicted, sp, gn, chosen, eq_comm]
      · have hg : ¬ General m w := fun h => gn ((general facts w).mp h)
        cases a <;> simp [Applies, hs, hg, predicted, sp, gn]
  · intro w
    rw [general facts, special facts]
    exact ⟨And.right, fun h => ⟨specialIsGeneral h,h⟩⟩

theorem editorialSchedule : ScheduleClaim editorial := schedule editorialFacts
theorem printedSchedule : ScheduleClaim printed := schedule printedFacts

private theorem derived {m : Matrix} (sched : ScheduleClaim m) (order : Slot → Slot)
    (preword : List Phone) (w : Window) (tail out : List Phone) :
    Derives m order preword w tail out ↔ out = preword ++ emit w (predicted order w) ++ tail := by
  simp [Derives, sched.1]

private theorem probeAction (order : Slot → Slot) (i : Slot) :
    predicted order (insideA i) = .ordered (order i) := by cases i <;> rfl

private theorem spelling (i j : Slot) :
    published i = pre i ++ emit (insideA i) (.ordered j) ++ post i ↔ j = i := by
  cases i <;> cases j <;> simp [published,pre,post,emit,insideA,outputPair,rightPhone]
private theorem canonicalSpelling (i : Slot) :
    pre i ++ emit (insideA i) (.ordered i) ++ post i = published i :=
  ((spelling i i).mpr rfl).symm

private theorem lexical {m : Matrix} (sched : ScheduleClaim m) : CaseClaim m := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i surface
    rw [derived sched, probeAction]
    exact Iff.rfl.trans (by rw [id_eq, canonicalSpelling])
  · intro order i
    rw [derived sched, probeAction]
    exact spelling i (order i)
  · intro order surface
    rw [derived sched]
    rfl
  · intro order surface
    rw [derived sched]
    rfl
  · intro order a
    exact sched.1 order _ a
  · intro order a
    exact sched.1 order _ a

theorem editorialCases : CaseClaim editorial := lexical editorialSchedule
theorem printedCases : CaseClaim printed := lexical printedSchedule

private theorem literary {m : Matrix} (sched : ScheduleClaim m) : LiteraryClaim m := by
  constructor
  · intro order surface
    rw [derived sched]
    rfl
  · intro surface
    rw [derived sched]
    rfl

theorem editorialLiterary : LiteraryClaim editorial := literary editorialSchedule
theorem printedLiterary : LiteraryClaim printed := literary printedSchedule

/-- Any injective selector agreeing with identity on observed arguments is
identifiable precisely when there are no two distinct unobserved arguments. -/
theorem observationCriterion {α : Type} (seen : α → Prop) :
    ((∀ order : α → α, OneToOne order → (∀ i, seen i → order i = i) → order = id) ↔
      CoversPairs seen) := by
  classical
  constructor
  · intro unique a b distinct
    by_cases ha : seen a
    · exact Or.inl ha
    by_cases hb : seen b
    · exact Or.inr hb
    let swap (x : α) : α := if x = a then b else if x = b then a else x
    have twice (x : α) : swap (swap x) = x := by
      by_cases xa : x = a
      · subst x; simp [swap,Ne.symm distinct]
      by_cases xb : x = b
      · subst x; simp [swap,Ne.symm distinct]
      · simp [swap,xa,xb]
    have injection : OneToOne swap := by
      intro x y eq
      simpa only [twice] using congrArg swap eq
    have fixed (x : α) (hx : seen x) : swap x = x := by
      have xa : x ≠ a := fun e => ha (e ▸ hx)
      have xb : x ≠ b := fun e => hb (e ▸ hx)
      simp [swap,xa,xb]
    have e := congrFun (unique swap injection fixed) a
    have ba : b = a := by simpa [swap] using e
    exact False.elim (distinct ba.symm)
  · intro cover order inject fixed
    funext x
    by_cases h : order x = x
    · exact h
    rcases cover x (order x) (Ne.symm h) with a | b
    · exact fixed x a
    · exact (inject (order x) x (fixed (order x) b))

private theorem identify {m : Matrix} (casesClaim : CaseClaim m) : IdentifiesClaim m := by
  intro seen
  simpa only [casesClaim.2.1] using (observationCriterion (α := Slot) seen)

theorem editorialIdentification : IdentifiesClaim editorial := identify editorialCases
theorem printedIdentification : IdentifiesClaim printed := identify printedCases

theorem features : FeaturesClaim := by intro i; cases i <;> rfl

theorem checked : PanelClaim :=
  ⟨Rule8237.checked,sourceOrder,editorialSchedule,printedSchedule,editorialCases,printedCases,
    editorialLiterary,printedLiterary,editorialIdentification,printedIdentification,features⟩

end Panini.Project3.DoctoralPanel
