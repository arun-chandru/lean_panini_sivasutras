import CompanionCapacity

set_option autoImplicit false
set_option warningAsError true

namespace Panini.Project3.Companion
open Band

private abbrev Cost {α : Type} (price : α → Nat) (l : List α) := (l.map price).sum

private theorem costMono {α : Type} [DecidableEq α] (price : α → Nat)
    (l m : List α) (hc : ∀ x, l.count x ≤ m.count x) : Cost price l ≤ Cost price m := by
  induction l generalizing m with
  | nil => simp [Cost]
  | cons a l ih =>
    have hp := hc a
    simp only [List.count_cons,beq_self_eq_true,ite_true] at hp
    have hm : a ∈ m := List.count_pos_iff.mp (by omega)
    have hnext (x : α) : l.count x ≤ (m.erase a).count x := by
      have h := hc x
      rw [List.count_cons] at h
      rw [List.count_erase]
      split <;> split at h <;> simp_all <;> omega
    have hn := ih (m.erase a) hnext
    have he := ((List.perm_cons_erase hm).map price).sum_nat
    change Cost price (a :: l) ≤ Cost price m
    change Cost price m = Cost price (a :: m.erase a) at he
    rw [he]
    simpa only [Cost,List.map_cons,List.sum_cons,Nat.add_le_add_iff_left] using hn

private def allBands : List Band := [vowel,hub,semiNasal,voiced,voiceless,sibilant]

private theorem countOnce {α : Type} [DecidableEq α] {l : List α} (hn : l.Nodup)
    {x : α} (hx : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    rw [List.count_cons]
    by_cases he : a = x
    · subst a; simp [List.count_eq_zero_of_not_mem ha]
    · have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      simp [he,ih ht hxl]

private theorem allPerm {sz : Band → Nat} {a : List (Letter sz)} (hc : CompleteWord a)
    (hn : a.Nodup) : (expand sz allBands).Perm a := by
  apply List.perm_iff_count.mpr
  intro x
  rw [countExpand,countOnce hn (hc x)]
  generalize x.1 = g
  cases g <;> decide

private theorem groupPerm {sz : Band → Nat} {a : List (Letter sz)} (hc : CompleteWord a)
    (hn : a.Nodup) (g : Band) : (bandBlock sz g).Perm (a.filter (fun x => decide (x.1 = g))) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [countBlock]
  by_cases he : x.1 = g
  · rw [List.count_filter (by simp [he]), countOnce hn (hc x)]
    simp [he]
  · have hm : x ∉ a.filter (fun y => decide (y.1 = g)) := by simp [he]
    simp [Ne.symm he,List.count_eq_zero_of_not_mem hm]

private def hx (sz : Band → Nat) (positive : ∀ g, 0 < sz g) : Letter sz := ⟨hub,⟨0,positive hub⟩⟩

private theorem hubMatch {sz : Band → Nat} (positive : ∀ g, 0 < sz g) (hs : sz hub = 1)
    (x : Letter sz) : x.1 = hub ↔ x = hx sz positive := by
  obtain ⟨g,i⟩ := x
  constructor
  · intro he
    change g = hub at he
    subst g
    have hi := i.isLt
    have hval : i.val = 0 := by omega
    exact congrArg (fun j : Fin (sz hub) => (⟨hub,j⟩ : Letter sz)) (Fin.ext hval)
  · exact fun h => congrArg Sigma.fst h

private theorem hubCount {sz : Band → Nat} (pos : ∀ g, 0 < sz g) (hs : sz hub = 1)
    (w : List (Letter sz)) : OneHub w ↔ w.count (hx sz pos) = 1 := by
  unfold OneHub
  rw [List.count_eq_length_filter]
  have f : w.filter (fun x => decide (x.1 = hub)) = w.filter (fun x => x == hx sz pos) := by
    apply List.filter_congr
    intro x _
    by_cases h : x.1 = hub
    · rw [decide_eq_true h,(hubMatch pos hs x).mp h] <;> simp
    · have hne : x ≠ hx sz pos := fun he => h ((hubMatch pos hs x).mpr he)
      simpa [h] using hne
  rw [f]

private def Smallest {α : Type} (ok : List α → Prop) (μ : List α → Nat) (n : Nat) : Prop :=
  (∃ w, ok w ∧ μ w = n) ∧ ∀ w, ok w → n ≤ μ w

private theorem minima {sz : Band → Nat} (pos : ∀ g, 0 < sz g) (hs : sz hub = 1)
    (μ : List (Letter sz) → Nat)
    (mono : ∀ a b, (∀ x, a.count x ≤ b.count x) → μ a ≤ μ b) :
    let d := fun p => μ (witness sz p)
    Smallest (FiveWord sz) μ (min (d .repeatH) (min (d .repeatB) (d .repeatK))) ∧
    Smallest (fun w => FiveWord sz w ∧ OneHub w) μ (min (d .repeatB) (d .repeatK)) := by
  let d := fun p => μ (witness sz p)
  have one (p : Layout) (hp : p = .repeatB ∨ p = .repeatK) : OneHub (witness sz p) := by
    apply (hubCount pos hs _).mpr
    rw [witnessCount]
    rcases hp with rfl|rfl <;> rfl
  have dominates (w : List (Letter sz)) (hw : FiveWord sz w) :
      ∃ p, (∀ x, (witness sz p).count x ≤ w.count x) := by
    have hr := (capacity sz pos hs (fun x => w.count x)).mp ⟨w,hw,fun _ => Nat.le_refl _⟩
    have go (p : Layout) (h : AtLeastOneMore (fun x => w.count x) (extra p)) :
        ∀ x, (witness sz p).count x ≤ w.count x := fun x => (witnessCount sz p x) ▸ h x
    rcases hr with h|h|h
    · exact ⟨.repeatH,go .repeatH h⟩
    · exact ⟨.repeatB,go .repeatB h⟩
    · exact ⟨.repeatK,go .repeatK h⟩
  have good := witnessValid sz pos
  have hb := one .repeatB (.inl rfl)
  have hk := one .repeatK (.inr rfl)
  change Smallest _ μ (min (d .repeatH) (min (d .repeatB) (d .repeatK))) ∧ Smallest _ μ (min (d .repeatB) (d .repeatK))
  constructor
  · constructor
    · by_cases h : d .repeatH ≤ min (d .repeatB) (d .repeatK)
      · exact ⟨_,good .repeatH,(Nat.min_eq_left h).symm⟩
      · by_cases t : d .repeatB ≤ d .repeatK
        · exact ⟨_,good .repeatB,by change d .repeatB = _; omega⟩
        · exact ⟨_,good .repeatK,by change d .repeatK = _; omega⟩
    · intro w hw
      obtain ⟨p,hp⟩ := dominates w hw
      have q : d p ≤ μ w := mono _ _ hp
      cases p <;> omega
  · constructor
    · by_cases t : d .repeatB ≤ d .repeatK
      · exact ⟨_,⟨good .repeatB,hb⟩,(Nat.min_eq_left t).symm⟩
      · exact ⟨_,⟨good .repeatK,hk⟩,by change d .repeatK = _; omega⟩
    · rintro w ⟨hw,how⟩
      obtain ⟨p,hp⟩ := dominates w hw
      have q : d p ≤ μ w := mono _ _ hp
      cases p with
      | repeatH =>
        have h := hp (hx sz pos)
        rw [witnessCount] at h
        have he := (hubCount pos hs w).mp how
        change 2 ≤ w.count (hx sz pos) at h
        omega
      | repeatB => omega
      | repeatK => omega

private theorem costUnit {α : Type} (w : List α) : Cost (fun _ => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [Cost] at *; omega

private theorem witnessLength (sz : Band → Nat) (p : Layout) : (witness sz p).length =
    baseSize sz + (match p with | .repeatH => sz hub | .repeatB => sz voiced + sz semiNasal | .repeatK => sz voiced + sz voiceless) := by
  cases p <;> simp [witness,expand,plan,bandBlock,baseSize] <;> omega

theorem weighted : WeightedClaim := by
  intro sz pos hs
  have mono (a b : List (Letter sz)) (h : ∀ x, a.count x ≤ b.count x) : a.length ≤ b.length := by
    simpa only [costUnit] using (costMono (fun _ => 1) a b h)
  have hh := minima pos hs List.length mono
  dsimp only at hh
  have hz := pos voiced
  have hb := pos semiNasal
  have hk := pos voiceless
  simp only [witnessLength,hs] at hh
  have e : min (baseSize sz + 1) (min (baseSize sz + (sz voiced + sz semiNasal)) (baseSize sz + (sz voiced + sz voiceless))) = baseSize sz + 1 := by omega
  have t : min (baseSize sz + (sz voiced + sz semiNasal)) (baseSize sz + (sz voiced + sz voiceless)) = baseSize sz + sz voiced + min (sz semiNasal) (sz voiceless) := by omega
  rw [e,t] at hh
  exact hh

private theorem witnessCost {sz : Band → Nat} (price : Letter sz → Nat) (p : Layout) :
    let group := fun g => Cost price (bandBlock sz g)
    Cost price (witness sz p) = Cost price (expand sz allBands) +
      (match p with | .repeatH => group hub | .repeatB => group voiced + group semiNasal | .repeatK => group voiced + group voiceless) := by
  cases p <;> simp [witness,expand,plan,allBands,Cost,List.sum_append] <;> omega

theorem priced : PricedClaim := by
  intro sz pos hs alphabet price hc hn _
  let base := Cost price alphabet
  let group := fun g => Cost price (alphabet.filter (fun x => decide (x.1 = g)))
  let rest := group voiced + min (group semiNasal) (group voiceless)
  have hb : Cost price (expand sz allBands) = base := ((allPerm hc hn).map price).sum_nat
  have hg (g : Band) : Cost price (bandBlock sz g) = group g := ((groupPerm hc hn g).map price).sum_nat
  have hcost (p : Layout) : Cost price (witness sz p) = base +
      (match p with | .repeatH => group hub | .repeatB => group voiced + group semiNasal | .repeatK => group voiced + group voiceless) := by
    rw [witnessCost,hb]; cases p <;> simp [hg]
  have hh := minima pos hs (Cost price) (costMono price)
  dsimp only at hh
  simp only [hcost] at hh
  have e : min (base + group hub) (min (base + (group voiced + group semiNasal)) (base + (group voiced + group voiceless))) = base + min (group hub) rest := by dsimp only [rest]; omega
  have t : min (base + (group voiced + group semiNasal)) (base + (group voiced + group voiceless)) = base + rest := by dsimp only [rest]; omega
  rw [e,t] at hh
  exact hh

end Panini.Project3.Companion
