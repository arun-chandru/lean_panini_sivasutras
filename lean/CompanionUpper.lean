import Spec

set_option autoImplicit false
set_option warningAsError true

namespace Panini.Project3.Companion
open Band

def bandBlock (sz : Band → Nat) (g : Band) : List (Letter sz) :=
  (List.finRange (sz g)).map (fun i => ⟨g,i⟩)

theorem memBlock {sz : Band → Nat} {g : Band} {x : Letter sz} :
    x ∈ bandBlock sz g ↔ x.1 = g := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact (congrArg Sigma.fst hi).symm
  · obtain ⟨t,i⟩ := x
    intro h
    change t = g at h
    subst t
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private theorem countNodup {α : Type} [DecidableEq α] (x : α) (l : List α) (hn : l.Nodup) :
    l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [List.count_cons,ih hn]
    by_cases he : a = x
    · subst a; simp [ha]
    · simp [he,Ne.symm he]

theorem countBlock {sz : Band → Nat} (g : Band) (x : Letter sz) :
    (bandBlock sz g).count x = if g = x.1 then 1 else 0 := by
  have hnodup : (bandBlock sz g).Nodup := by
    unfold bandBlock List.Nodup
    rw [List.pairwise_map]
    apply (List.nodup_finRange (sz g)).imp
    intro a b hab heq
    exact hab (by simpa using heq)
  rw [countNodup _ _ hnodup]
  by_cases he : g = x.1 <;> simp [memBlock, he, eq_comm]

def expand (sz : Band → Nat) (gs : List Band) : List (Letter sz) :=
  gs.flatMap (bandBlock sz)

theorem memExpand {sz : Band → Nat} {gs : List Band} {x : Letter sz} :
    x ∈ expand sz gs ↔ x.1 ∈ gs := by
  simp only [expand,List.mem_flatMap,memBlock]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg
  · intro h; exact ⟨x.1,h,rfl⟩

theorem countExpand (sz : Band → Nat) (gs : List Band) (x : Letter sz) :
    (expand sz gs).count x = gs.count x.1 := by
  induction gs with
  | nil => simp [expand]
  | cons g gs ih =>
    change ((bandBlock sz g) ++ (expand sz gs)).count x = _
    rw [List.count_append, countBlock, ih, List.count_cons]
    by_cases h : g = x.1 <;> simp [h, Nat.add_comm]

inductive Layout where | repeatH | repeatB | repeatK
  deriving DecidableEq

def plan : Layout → List Band
  | .repeatH => [vowel,hub,semiNasal,voiced,voiceless,sibilant,hub]
  | .repeatB => [voiced,semiNasal,vowel,hub,sibilant,voiced,voiceless,semiNasal]
  | .repeatK => [voiceless,voiced,semiNasal,vowel,hub,sibilant,voiceless,voiced]

def extra : Layout → List Band
  | .repeatH => [hub]
  | .repeatB => [voiced,semiNasal]
  | .repeatK => [voiced,voiceless]

private def window : Layout → Five → Nat × Nat
  | .repeatH, .aM => (0,3) | .repeatH, .shaL => (5,2)
  | .repeatH, .aSh => (0,4) | .repeatH, .jhaL => (3,4) | .repeatH, .yaY => (2,3)
  | .repeatB, .aM => (1,3) | .repeatB, .shaL => (3,2)
  | .repeatB, .aSh => (0,4) | .repeatB, .jhaL => (3,4) | .repeatB, .yaY => (5,3)
  | .repeatK, .aM => (2,3) | .repeatK, .shaL => (4,2)
  | .repeatK, .aSh => (1,4) | .repeatK, .jhaL => (4,4) | .repeatK, .yaY => (0,3)

abbrev witness (sz : Band → Nat) (p : Layout) := expand sz (plan p)

theorem witnessCount (sz : Band → Nat) (p : Layout) (x : Letter sz) :
    (witness sz p).count x = if x.1 ∈ extra p then 2 else 1 := by
  rw [countExpand]
  generalize x.1 = g
  cases p <;> cases g <;> decide

theorem witnessValid (sz : Band → Nat) (positive : ∀ g, 0 < sz g) (p : Layout) :
    FiveWord sz (witness sz p) := by
  constructor
  · intro x
    apply memExpand.mpr
    generalize x.1 = g
    cases p <;> cases g <;> decide
  · intro f
    let gs := plan p
    let off := (window p f).1
    let width := (window p f).2
    let pre := gs.take off
    let mid := (gs.drop off).take width
    let post := (gs.drop off).drop width
    have shape : ∀ g, g ∈ mid ↔ g ∈ bands f := by
      intro g; cases p <;> cases f <;> cases g <;> decide
    have someBand : ∃ g, g ∈ bands f := by cases f <;> first | exact ⟨hub,by decide⟩ | exact ⟨voiced,by decide⟩
    obtain ⟨g,hg⟩ := someBand
    refine ⟨expand sz pre,expand sz mid,expand sz post,?_,?_,?_⟩
    · have hf : pre ++ mid ++ post = gs := by
        dsimp [pre,mid,post]
        rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
      simpa only [expand,List.flatMap_append] using (congrArg (expand sz) hf).symm
    · have hm : (⟨g,⟨0,positive g⟩⟩ : Letter sz) ∈ expand sz mid := memExpand.mpr ((shape g).mpr hg)
      intro he; simp [he] at hm
    · intro x; exact memExpand.trans (shape x.1)

theorem capacityUpper (sz : Band → Nat) (positive : ∀ g, 0 < sz g)
    (cap : Letter sz → Nat)
    (hc : AtLeastOneMore cap [hub] ∨ AtLeastOneMore cap [voiced,semiNasal] ∨
      AtLeastOneMore cap [voiced,voiceless]) :
    ∃ w, FiveWord sz w ∧ ∀ x, w.count x ≤ cap x := by
  have go (p : Layout) (h : AtLeastOneMore cap (extra p)) :
      ∃ w, FiveWord sz w ∧ ∀ x, w.count x ≤ cap x :=
    ⟨witness sz p, witnessValid sz positive p, fun x => (witnessCount sz p x) ▸ h x⟩
  rcases hc with h|h|h
  · exact go .repeatH h
  · exact go .repeatB h
  · exact go .repeatK h

end Panini.Project3.Companion
