import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Defs

/-! Propagation along a path through lists of at least two colors. -/
namespace Four.RingProof
open Finset

abbrev Color := Fin 5

theorem avoid (a b c : Color) : ∃ x : Color, x ≠ 0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have h : ({0,a,b,c} : Finset Color).card < (univ : Finset Color).card := by
    rw [card_univ, Fintype.card_fin]
    have h₀ := card_insert_le (0 : Color) {a,b,c}
    have h₁ := card_insert_le a {b,c}
    have h₂ := card_insert_le b {c}
    rw [card_singleton] at h₂
    omega
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨x, by simpa only [mem_insert, mem_singleton, not_or] using hx⟩

def Allows (a b x : Color) := x ≠ 0 ∧ x ≠ a ∧ x ≠ b

def Two (L : Color → Prop) := ∃ x y, x ≠ y ∧ L x ∧ L y

theorem two_allows (a b : Color) : Two (Allows a b) := by
  obtain ⟨x, hx, ha, hb, _⟩ := avoid a b 0
  obtain ⟨y, hy, hy₁, hy₂, hy₃⟩ := avoid a b x
  exact ⟨x, y, Ne.symm hy₃, ⟨hx, ha, hb⟩, hy, hy₁, hy₂⟩

def Next (A L : Color → Prop) (z : Color) := L z ∧ ∃ t, A t ∧ t ≠ z

def Alt (A B : Color → Prop) (x y : Color) := Two A ∨ Two B ∨ (A x ∧ B y)

variable {A B A' B' L : Color → Prop} {x y : Color}

theorem Two.mono (ha : Two A) (h : ∀ t, A t → B t) : Two B := by
  obtain ⟨u,v,huv,hu,hv⟩ := ha
  exact ⟨u, v, huv, h u hu, h v hv⟩

theorem Alt.mono (h : Alt A B x y) (ha : ∀ t, A t → A' t) (hb : ∀ t, B t → B' t) :
    Alt A' B' x y := by
  rcases h with h | h | ⟨h₁,h₂⟩
  · exact .inl (h.mono ha)
  · exact .inr (.inl (h.mono hb))
  · exact .inr (.inr ⟨ha x h₁, hb y h₂⟩)


private theorem two_next (ha : Two A) (hl : Two L) : Two (Next A L) := by
  obtain ⟨u,v,huv,hu,hv⟩ := ha
  apply hl.mono
  intro t ht
  by_cases h : u = t
  · exact ⟨ht, v, hv, h ▸ huv.symm⟩
  · exact ⟨ht, u, hu, h⟩

theorem Alt.step (h : Alt A B x y) (hxy : x ≠ y) (hl : Two L) :
    Alt (Next A L) (Next B L) y x := by
  rcases h with h | h | ⟨ha,hb⟩
  · exact .inl (two_next h hl)
  · exact .inr (.inl (two_next h hl))
  by_cases hx : L x
  · by_cases hy : L y
    · exact .inr (.inr ⟨⟨hy, x, ha, hxy⟩, hx, y, hb, hxy.symm⟩)
    · exact .inr (.inl (hl.mono (fun t ht => ⟨ht, y, hb, fun e => hy (e.symm ▸ ht)⟩)))
  · exact .inl (hl.mono (fun t ht => ⟨ht, x, ha, fun e => hx (e.symm ▸ ht)⟩))

def Goal {n : ℕ} [NeZero n] (f g : Fin n → Color) : Prop :=
  ∃ c : Fin n → Color, (∀ i, c i ≠ f i) ∧ (∀ i, c i ≠ c (i+1)) ∧
    (∀ i, c i ≠ 0 → c i ≠ c (i+1+1)) ∧
    (∀ i, c i = 0 → c (i+1) ≠ g i ∧ c (i-1) ≠ g i)

end Four.RingProof

/-! A chain has two zero ends. Gaps of three and four each add two
boundary vertices, with one extra vertex to fill in a gap of four. -/
namespace Four.RingProof

variable {f g : ℕ → Color} {m n : ℕ} {x y u v : Color}

def Chain (f g : ℕ → Color) (m : ℕ) (x y : Color) : Prop :=
  ∃ c : ℕ → Color, c 0 = 0 ∧ c 1 = x ∧ c (m-1) = y ∧ c m = 0 ∧
    (∀ i < m, c i ≠ f i ∧ c i ≠ c (i+1) ∧
      (c i = 0 → c (i+1) ≠ g i) ∧ (c (i+1) = 0 → c i ≠ g (i+1))) ∧
    (∀ i, i+2 ≤ m → c i ≠ 0 → c i ≠ c (i+2))

theorem join (hm : 3 ≤ m) (hn : 3 ≤ n) (h : Chain f g m x y)
    (k : Chain (fun i => f (m+i)) (fun i => g (m+i)) n u v) (hy : y ≠ u) :
    Chain f g (m+n) x v := by
  obtain ⟨a, _, ax, ay, am, ha, hha⟩ := h
  obtain ⟨b, b₀, bu, bv, bn, hb, hhb⟩ := k
  let c (i : ℕ) := if i ≤ m then a i else b (i-m)
  have left (i : ℕ) (hi : i ≤ m) : c i = a i := ite_eq_left hi
  have right (j : ℕ) : c (m+j) = b j := by
    by_cases hj : j = 0
    · simp [c, hj, am, b₀]
    · simp [c, show ¬ m+j ≤ m by omega]
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [left 0 (by omega)]
  · rw [left 1 (by omega), ax]
  · rw [show m+n-1 = m+(n-1) by omega, right, bv]
  · rw [right, bn]
  · intro i hi
    by_cases h : i < m
    · rw [left i (by omega), left (i+1) (by omega)]
      exact ha i h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [Nat.add_assoc, right, right]
      exact hb j (by omega)
  · intro i hi
    by_cases h : m ≤ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_assoc, right, right]
      exact hhb j (by omega)
    · by_cases l : i+2 ≤ m
      · rw [left i (by omega), left (i+2) l]
        exact hha i l
      · rw [show i = m-1 by omega, left _ (by omega), ay,
          show m-1+2 = m+1 by omega, right, bu]
        exact fun _ => hy

private theorem chain_three (hf : f 0 ≠ 0)
    (hx : Allows (f 1) (g 0) x) (hy : Allows (f 2) (g 3) y) (hxy : x ≠ y) :
    Chain f g 3 x y := by
  obtain ⟨hx,hx₁,hx₂⟩ := hx
  obtain ⟨hy,hy₁,hy₂⟩ := hy
  refine ⟨fun i => if i = 1 then x else if i = 2 then y else 0,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [hx, hy, hx.symm, hf.symm, hx₁, hx₂, hy₁, hy₂, hxy]
  · intro i hi
    have : i ≤ 1 := by omega
    interval_cases i <;> simp [hx]

private theorem chain_four (hf : f 0 ≠ 0)
    (hx : Allows (f 1) (g 0) x) (hy : Allows (f 3) (g 4) y) (hxy : x ≠ y) :
    Chain f g 4 x y := by
  obtain ⟨hx,hx₁,hx₂⟩ := hx
  obtain ⟨hy,hy₁,hy₂⟩ := hy
  obtain ⟨z,hz,hz₁,hzx,hzy⟩ := avoid (f 2) x y
  refine ⟨fun i => if i = 1 then x else if i = 2 then z else if i = 3 then y else 0,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;>
      simp [hx, hy, hz, hx.symm, hf.symm, hx₁, hx₂, hy₁, hy₂, hz₁, hzx.symm, hzy]
  · intro i hi
    have : i ≤ 2 := by omega
    interval_cases i <;> simp [hz, hxy]

theorem short (hn : n = 3 ∨ n = 4) (hf : f 0 ≠ 0)
    (hx : Allows (f 1) (g 0) x) (hy : Allows (f (n-1)) (g n) y) (hxy : x ≠ y) :
    Chain f g n x y := by
  rcases hn with rfl | rfl
  · exact chain_three hf hx hy hxy
  · exact chain_four hf hx hy hxy

private theorem base_alt (hn : n = 3 ∨ n = 4) (hf : f 0 ≠ 0)
    (hxy : x ≠ y) (hx : Allows (f 1) (g 0) x) (hy : Allows (f 1) (g 0) y) :
    Alt (Chain f g n x) (Chain f g n y) y x := by
  have h : Alt (· = x) (· = y) x y := .inr (.inr ⟨rfl, rfl⟩)
  apply (h.step hxy (two_allows (f (n-1)) (g n))).mono
  · rintro t ⟨ht, _, rfl, hxt⟩
    exact short hn hf hx ht hxt
  · rintro t ⟨ht, _, rfl, hyt⟩
    exact short hn hf hy ht hyt

private theorem append_alt (hm : 3 ≤ m) (hn : n = 3 ∨ n = 4) (hf : f m ≠ 0)
    (hxy : x ≠ y) (h : Alt (Chain f g m x) (Chain f g m y) y x) :
    Alt (Chain f g (m+n) x) (Chain f g (m+n) y) y x := by
  have h₁ := h.step hxy.symm (two_allows (f (m+1)) (g m))
  have h₂ := h₁.step hxy (two_allows (f (m+(n-1))) (g (m+n)))
  apply h₂.mono
  · rintro t ⟨ht, a, ⟨ha, b, hb, hba⟩, hat⟩
    exact join hm (by omega) hb (short hn hf ha ht hat) hba
  · rintro t ⟨ht, a, ⟨ha, b, hb, hba⟩, hat⟩
    exact join hm (by omega) hb (short hn hf ha ht hat) hba

private theorem chain_alt (hf : ∀ i, f i ≠ 0) (hxy : x ≠ y)
    (hx : Allows (f 1) (g 0) x) (hy : Allows (f 1) (g 0) y)
    (hn : 3 ≤ n) (hne : n ≠ 5) :
    Alt (Chain f g n x) (Chain f g n y) y x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n = 3 ∨ n = 4
    · exact base_alt hs (hf 0) hxy hx hy
    obtain ⟨m,k,hm,hm',hk,rfl⟩ :
        ∃ m k : ℕ, 3 ≤ m ∧ m ≠ 5 ∧ (k = 3 ∨ k = 4) ∧ n = m+k := by
      by_cases he : n = 8
      · exact ⟨4, 4, by omega, by omega, .inr rfl, he⟩
      · exact ⟨n-3, 3, by omega, by omega, .inl rfl, by omega⟩
    exact append_alt hm hk (hf m) hxy (ih m (by omega) hm hm')

private theorem two_closes {x : Color} (h : Two (Chain f g n x)) :
    ∃ y, Chain f g n x y ∧ y ≠ x := by
  obtain ⟨u,v,huv,hu,hv⟩ := h
  by_cases h : v = x
  · exact ⟨u, hu, h ▸ huv⟩
  · exact ⟨v, hv, h⟩

theorem close_chain (hf : ∀ i, f i ≠ 0) (g : ℕ → Color) (hn : 3 ≤ n) (hne : n ≠ 5) :
    ∃ x y, Chain f g n x y ∧ y ≠ x := by
  obtain ⟨x,y,hxy,hx,hy⟩ := two_allows (f 1) (g 0)
  rcases chain_alt hf hxy hx hy hn hne with h | h | ⟨h,_⟩
  · exact ⟨x, two_closes h⟩
  · exact ⟨y, two_closes h⟩
  · exact ⟨x,y,h,hxy.symm⟩

end Four.RingProof

/-! A five-cycle only fails when all the forbidden and reserved color pairs coincide. -/
namespace Four.RingProof

def Trio (a b c s t : Color) : Prop :=
  ∃ x y z : Color, Allows a s x ∧ Allows b t y ∧
    (z ≠ 0 ∧ z ≠ c ∧ z ≠ s ∧ z ≠ t) ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x

variable {a b c s t : Color}

private theorem Trio.swap (h : Trio a b c s t) : Trio b a c t s := by
  obtain ⟨x,y,z,hx,hy,⟨hz,hc,hs,ht⟩,hxy,hyz,hzx⟩ := h
  exact ⟨y,x,z,hy,hx,⟨hz,hc,ht,hs⟩,hxy.symm,hzx.symm,hyz.symm⟩

private theorem trio_ne (h : ¬Trio a b c s t) : a ≠ s := by
  rintro rfl
  obtain ⟨z,hz,hc,ha,ht⟩ := avoid c a t
  obtain ⟨y,hy,hb,hyt,hyz⟩ := avoid b t z
  obtain ⟨x,hx,hxa,hxy,hxz⟩ := avoid a y z
  exact h ⟨x,y,z,⟨hx,hxa,hxa⟩,⟨hy,hb,hyt⟩,⟨hz,hc,ha,ht⟩,hxy,hyz,hxz.symm⟩

private theorem trio_inclusion (h : ¬Trio a b c s t)
    {u : Color} (hu : u ≠ 0) (ha : u = a ∨ u = s) : u = b ∨ u = t := by
  by_contra! hy
  obtain ⟨z,hz,hc,hs,ht⟩ := avoid c s t
  by_cases he : z = u
  · obtain ⟨y,hy,hb,hyt,hyz⟩ := avoid b t z
    obtain ⟨x,hx,hxa,hxs,hxy⟩ := avoid a s y
    have hzx : z ≠ x := by
      rcases ha with h | h
      · exact (he.trans h).symm ▸ hxa.symm
      · exact (he.trans h).symm ▸ hxs.symm
    exact h ⟨x,y,z,⟨hx,hxa,hxs⟩,⟨hy,hb,hyt⟩,⟨hz,hc,hs,ht⟩,hxy,hyz,hzx⟩
  · obtain ⟨x,hx,hxa,hxs,hxz⟩ := avoid a s z
    have hxu : x ≠ u := by rcases ha with rfl | rfl <;> assumption
    exact h ⟨x,u,z,⟨hx,hxa,hxs⟩,⟨hu,hy⟩,⟨hz,hc,hs,ht⟩,hxu,(Ne.symm he),hxz.symm⟩

private theorem trio_fail (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (h : ¬Trio a b c s t) :
    (a = b ∧ a = c ∧ s = t) ∨ (a ≠ b ∧ a = t ∧ b = s) := by
  by_cases he : a = b
  · subst b
    have hn := trio_ne h
    have hst := (trio_inclusion h hs (.inr rfl)).resolve_left hn.symm
    subst t
    refine .inl ⟨rfl, ?_, rfl⟩
    by_contra hne
    obtain ⟨x,hx,hxa,hxs,_⟩ := avoid a s 0
    obtain ⟨y,hy,hya,hys,hyx⟩ := avoid a s x
    exact h ⟨x,y,a,⟨hx,hxa,hxs⟩,⟨hy,hya,hys⟩,⟨ha,hne,hn,hn⟩,hyx.symm,hya,hxa.symm⟩
  · exact .inr ⟨he, (trio_inclusion h ha (.inl rfl)).resolve_left he,
      (trio_inclusion (fun h' => h (Trio.swap h')) hb (.inl rfl)).resolve_left (Ne.symm he)⟩

variable {f g : Fin 5 → Color}

private theorem try_five (hf : ∀ i, f i ≠ 0)
    (h : Trio (f 0) (f 1) (f 3) (g 4) (g 2)) : Goal f g := by
  obtain ⟨x,y,z,⟨hx,hxa,hxs⟩,⟨hy,hyb,hyt⟩,⟨hz,hzc,hzs,hzt⟩,hxy,hyz,hzx⟩ := h
  let p (i : Fin 5) := if i = 0 then x else if i = 1 then y else if i = 3 then z else 0
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hxa
    · exact hyb
    · exact (hf 2).symm
    · exact hzc
    · exact (hf 4).symm
  · intro i
    fin_cases i
    · exact hxy
    · exact hy
    · exact hz.symm
    · exact hz
    · exact hx.symm
  · intro i hi
    fin_cases i
    · exact hx
    · exact hyz
    · exact (hi rfl).elim
    · exact hzx
    · exact (hi rfl).elim
  · intro i he
    fin_cases i
    · exact (hx he).elim
    · exact (hy he).elim
    · exact ⟨hzt,hyt⟩
    · exact (hz he).elim
    · exact ⟨hxs,hzs⟩

private theorem shift_goal (j : Fin 5)
    (h : Goal (fun i => f (i+j)) (fun i => g (i+j))) : Goal f g := by
  obtain ⟨p,hf,ha,hd,hg⟩ := h
  have e : ∀ i : Fin 5, i+1-j = i-j+1 := by
    intro i
    rw [sub_add_eq_add_sub]
  have e' : ∀ i : Fin 5, i-1-j = i-j-1 := by
    intro i
    rw [sub_right_comm]
  refine ⟨fun i => p (i-j), ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [sub_add_cancel] using hf (i-j)
  · intro i
    dsimp only
    rw [e]
    exact ha _
  · intro i hi
    dsimp only
    rw [e, e]
    exact hd _ hi
  · intro i hi
    dsimp only
    rw [e, e']
    simpa only [sub_add_cancel] using hg _ hi

private theorem around (P : Fin 5 → Prop) (h : ∀ i, P i → P (i+1))
    {j : Fin 5} (hj : P j) : ∀ k, P k := by
  have h₁ := h j hj
  have h₂ := h _ h₁
  have h₃ := h _ h₂
  have h₄ := h _ h₃
  intro k
  obtain ⟨i,rfl⟩ : ∃ i, k = j+i := ⟨k-j, (add_sub_cancel ..).symm⟩
  fin_cases i
  · change P (j+0)
    simpa only [add_zero] using hj
  · exact h₁
  · rw [add_assoc] at h₂
    exact h₂
  · rw [add_assoc, add_assoc] at h₃
    exact h₃
  · rw [add_assoc, add_assoc, add_assoc] at h₄
    exact h₄

theorem five (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0) (hne : ∀ i, f i ≠ g i)
    (exc : ¬ (∀ i j, f i = f j ∧ g i = g j)) : Goal f g := by
  by_contra h
  have bad (j : Fin 5) :
      (f j = f (j+1) ∧ f j = f (j+3) ∧ g (j+4) = g (j+2)) ∨
      (f j ≠ f (j+1) ∧ f j = g (j+2) ∧ f (j+1) = g (j+4)) := by
    apply trio_fail (hf _) (hf _) (hg _)
    intro ht
    apply h
    apply shift_goal j
    apply try_five (fun i => hf (i+j))
    simpa only [zero_add, add_comm 1 j, add_comm 2 j, add_comm 3 j, add_comm 4 j] using ht
  have start : ∃ j, f j = f (j+1) := by
    by_contra! hall
    have h₀ := ((bad 0).resolve_left (fun e => hall _ e.1)).2.1
    have h₃ := ((bad 3).resolve_left (fun e => hall _ e.1)).2.2
    exact hall 4 (h₃.trans h₀.symm)
  obtain ⟨k,hk⟩ := start
  have hs : ∀ j, f j = f (j+1) := by
    apply around (fun i => f i = f (i+1)) _ hk
    intro j he
    have he' := ((bad j).resolve_right (fun e => e.1 he)).2.1
    by_contra h'
    have ht := ((bad (j+1)).resolve_left (fun e => h' e.1)).2.1
    rw [add_assoc] at ht
    exact hne (j+3) (he'.symm.trans (he.trans ht))
  have gs (j : Fin 5) : g j = g (j+2) := by
    have e := ((bad (j+3)).resolve_right (fun e => e.1 (hs _))).2.2
    rw [add_assoc, add_assoc, show (3+2 : Fin 5) = 0 by decide, add_zero] at e
    exact e.symm
  apply exc
  intro i j
  constructor
  · exact around (fun k => f i = f k) (fun k he => he.trans (hs k)) (j := i) rfl j
  · apply around (fun k => g i = g k) _ (j := i) rfl j
    intro k he
    have e := ((gs k).trans (gs _)).trans (gs _)
    rw [add_assoc, add_assoc] at e
    exact he.trans e

end Four.RingProof

/-! Coloring a cyclic list with an optional independent color at each vertex. -/
namespace Four
open scoped Fin.CommRing

namespace RingProof

private theorem generic {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h5 : n ≠ 5)
    (f g : Fin n → Color) (hf : ∀ i, f i ≠ 0) : Goal f g := by
  obtain ⟨x,y,⟨p,h0,hx,hy,hnp,step,far⟩,hne⟩ :=
    close_chain (f := fun i => f (i : Fin n)) (fun i => hf _) (fun i => g (i : Fin n)) hn h5
  let c (i : Fin n) := p i.val
  have wrap (k : ℕ) (hk : k ≤ n) : c (k : Fin n) = p k := by
    by_cases he : k = n
    · subst k
      simp [c, h0, hnp]
    · simp only [c, Fin.val_natCast, Nat.mod_eq_of_lt (show k < n by omega)]
  have next (i : Fin n) : c (i+1) = p (i.val+1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self] using
      wrap (i.val+1) (by omega)
  have step' (i : Fin n) : c i ≠ f i ∧ c i ≠ c (i+1) ∧
      (c i = 0 → c (i+1) ≠ g i) ∧ (c (i+1) = 0 → c i ≠ g (i+1)) := by
    rw [next]
    simpa only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self] using step i.val i.isLt
  refine ⟨c, fun i => (step' i).1, fun i => (step' i).2.1, ?_, ?_⟩
  · intro i hi
    by_cases h : i.val + 2 ≤ n
    · have e : c (i+1+1) = p (i.val+2) := by
        simpa only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self] using
          wrap (i.val+1+1) (by omega)
      rw [e]
      exact far i.val h hi
    · have he : i+1 = 0 := by
        have he := congrArg (fun k : ℕ => (k : Fin n)) (show i.val+1 = n by omega)
        simpa only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self, Fin.natCast_self] using he
      have e : c i = y := by
        change p i.val = y
        rw [show i.val = n-1 by omega, hy]
      rw [e, he, zero_add, show c 1 = x by
        have := wrap 1 (by omega)
        simpa only [Nat.cast_one, hx] using this]
      exact hne
  · intro i hi
    refine ⟨(step' i).2.2.1 hi, ?_⟩
    have h := (step' (i-1)).2.2.2
    rw [sub_add_cancel] at h
    exact h hi

end RingProof

theorem ring {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f g : Fin n → Fin 5)
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0) (hne : ∀ i, f i ≠ g i)
    (exc : n = 5 → ¬ (∀ i j, f i = f j ∧ g i = g j)) :
    ∃ c : Fin n → Fin 5, (∀ i, c i ≠ f i) ∧ (∀ i, c i ≠ c (i+1)) ∧
      (∀ i, c i ≠ 0 → c i ≠ c (i+1+1)) ∧
      (∀ i, c i = 0 → c (i+1) ≠ g i ∧ c (i-1) ≠ g i) := by
  by_cases h : n = 5
  · subst n
    exact RingProof.five hf hg hne (exc rfl)
  · exact RingProof.generic hn h f g hf

end Four
