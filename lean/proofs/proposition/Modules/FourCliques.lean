import Templates

/-! Choose and relabel four corners. -/
namespace Four.Tiling
open Finset
variable {V : Type} {K : Finset V} {t : V → V → Fin 4} {a b c d : V}

structure Order (K : Finset V) (a b c d : V) : Prop where
  ha : a ∈ K
  hb : b ∈ K
  hc : c ∈ K
  hd : d ∈ K
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  cover : ∀ x ∈ K, x = a ∨ x = b ∨ x = c ∨ x = d

theorem ordered [DecidableEq V] (h : Board K t) (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b) :
    ∃ c d, Order K a b c d := by
  have sub : ({a, b} : Finset V) ⊆ K := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨c, d, cd, eq⟩ := card_eq_two.mp
    (show (K \ {a, b}).card = 2 by rw [card_sdiff_of_subset sub, h.size, card_pair ab])
  obtain ⟨hc, ck⟩ := mem_sdiff.mp (show c ∈ K \ {a, b} by simp [eq])
  obtain ⟨hd, dk⟩ := mem_sdiff.mp (show d ∈ K \ {a, b} by simp [eq])
  simp only [mem_insert, mem_singleton, not_or] at ck dk
  refine ⟨c, d, ha, hb, hc, hd, ab, Ne.symm ck.1, Ne.symm dk.1, Ne.symm ck.2,
    Ne.symm dk.2, cd, ?_⟩
  intro x hx
  by_cases xa : x = a
  · exact .inl xa
  by_cases xb : x = b
  · exact .inr (.inl xb)
  have rest : x ∈ K \ {a, b} := mem_sdiff.mpr ⟨hx, by simp [xa, xb]⟩
  rw [eq, mem_insert, mem_singleton] at rest
  exact .inr (.inr rest)

theorem Order.swapCD (o : Order K a b c d) : Order K a b d c := by
  refine ⟨o.ha, o.hb, o.hd, o.hc, o.ab, o.ad, o.ac, o.bd, o.bc, o.cd.symm, ?_⟩
  exact fun x hx => (o.cover x hx).imp_right (fun e => e.imp_right Or.symm)

theorem Order.swapAB (o : Order K a b c d) : Order K b a c d := by
  refine ⟨o.hb, o.ha, o.hc, o.hd, o.ab.symm, o.bc, o.bd, o.ac, o.ad, o.cd, ?_⟩
  intro x hx
  rcases o.cover x hx with eq | eq | rest
  · exact .inr (.inl eq)
  · exact .inl eq
  · exact .inr (.inr rest)

variable [DecidableEq V] {k : Fin 4}

def index (a b c x : V) : Fin 4 :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else 3

theorem Order.values (o : Order K a b c d) :
    index a b c a = 0 ∧ index a b c b = 1 ∧ index a b c c = 2 ∧ index a b c d = 3 := by
  simp [index, o.ab.symm, o.ac.symm, o.ad.symm, o.bc.symm, o.bd.symm, o.cd.symm]

theorem Order.number (o : Order K a b c d) (h : Board K t)
    (ab : allowed k 0 1 (t a b)) (ac : allowed k 0 2 (t a c))
    (ad : allowed k 0 3 (t a d)) (bc : allowed k 1 2 (t b c))
    (bd : allowed k 1 3 (t b d)) (cd : allowed k 2 3 (t c d)) :
    Numbering K t k (index a b c) := by
  obtain ⟨ea, eb, ec, ed⟩ := o.values
  have row (x : V) (hx : x ∈ K) :
      (x = a ∧ index a b c x = 0) ∨ (x = b ∧ index a b c x = 1) ∨
      (x = c ∧ index a b c x = 2) ∨ (x = d ∧ index a b c x = 3) := by
    rcases o.cover x hx with rfl | rfl | rfl | rfl <;> simp [ea, eb, ec, ed]
  constructor
  · intro x hx y hy eq
    have rx := row x hx
    have ry := row y hy
    grind
  · intro i
    have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases split with rfl | rfl | rfl | rfl
    · exact ⟨_, o.ha, ea⟩
    · exact ⟨_, o.hb, eb⟩
    · exact ⟨_, o.hc, ec⟩
    · exact ⟨_, o.hd, ed⟩
  · intro x hx y hy xy
    have rev := h.sym _ hx _ hy xy
    have flipped := allowed_rev k (index a b c x) (index a b c y) (t x y)
    have rx := row x hx
    have ry := row y hy
    grind

end Four.Tiling

/-! Normalize the positions of the direct sides and colour-four markers. -/
namespace Four.Tiling

variable {V : Type} [DecidableEq V] {K : Finset V} {t : V → V → Fin 4} {a b c d : V}

def Numbered (K : Finset V) (t : V → V → Fin 4) : Prop :=
  ∃ k r, Numbering K t k r

theorem Order.none (o : Order K a b c d) (h : Board K t) (ab : t a b = 1)
    (absent : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t x y ≠ 0) : Numbered K t := by
  have ac := absent _ o.ha _ o.hc o.ac
  have ad := absent _ o.ha _ o.hd o.ad
  have bc := absent _ o.hb _ o.hc o.bc
  have bd := absent _ o.hb _ o.hd o.bd
  have cd := absent _ o.hc _ o.hd o.cd
  refine ⟨0, _, o.number h (by rw [ab]; decide) ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [allowed, side, ac, ad, bc, bd, cd]

/- A direct side excludes the four sides meeting it. -/
omit [DecidableEq V] in
theorem Order.cross (o : Order K a b c d) (h : Board K t) (ab : t a b = 0) :
    t a c ≠ 0 ∧ t a d ≠ 0 ∧ t b c ≠ 0 ∧ t b d ≠ 0 := by
  have ba : t b a = 0 := (h.sym _ o.hb _ o.ha o.ab.symm).trans ab
  exact ⟨fun eq => o.bc (h.direct _ o.ha _ o.hb _ o.hc o.ab o.ac ab eq),
    fun eq => o.bd (h.direct _ o.ha _ o.hb _ o.hd o.ab o.ad ab eq),
    fun eq => o.ac (h.direct _ o.hb _ o.ha _ o.hc o.ab.symm o.bc ba eq),
    fun eq => o.ad (h.direct _ o.hb _ o.ha _ o.hd o.ab.symm o.bd ba eq)⟩

theorem Order.one (o : Order K a b c d) (h : Board K t)
    (ab : t a b = 0) (cd : t c d ≠ 0) : Numbered K t := by
  obtain ⟨ac, ad, bc, bd⟩ := o.cross h ab
  refine ⟨1, _, o.number h (by rw [ab]; decide) ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [allowed, side, ac, ad, bc, bd, cd]

/- When the two direct sides are present, every corner has a low side
among its two cross sides. -/
omit [DecidableEq V] in
theorem Order.low (o : Order K a b c d) (h : Board K t) (ab : t a b = 0) :
    t a c = 1 ∨ t a d = 1 := by
  obtain ⟨x, hx, ax, low⟩ := h.low _ o.ha
  rcases o.cover x hx with eq | eq | eq | eq
  · exact (ax eq.symm).elim
  · rw [eq, ab] at low
    contradiction
  · exact .inl (eq ▸ low)
  · exact .inr (eq ▸ low)

omit [DecidableEq V] in
theorem Order.shift (o : Order K a b c d) : Order K c d a b := by
  refine ⟨o.hc, o.hd, o.ha, o.hb, o.cd, o.ac.symm, o.bc.symm, o.ad.symm,
    o.bd.symm, o.ab, ?_⟩
  intro x hx
  have := o.cover x hx
  grind

theorem Order.hasFour (o : Order K a b c d) (h : Board K t)
    (ab : t a b = 0) (cd : t c d = 0) (ad : t a d = 1) (bc : t b c = 1)
    (ac : t a c = 3) : Numbered K t := by
  have bd := (o.cross h ab).2.2.2
  refine ⟨2, _, o.number h ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [ab]
    decide
  · rw [ac]
    decide
  · rw [ad]
    decide
  · rw [bc]
    decide
  · simp [allowed, side, bd]
  · rw [cd]
    decide

theorem Order.lowPair (o : Order K a b c d) (h : Board K t)
    (ab : t a b = 0) (cd : t c d = 0) (ad : t a d = 1) (bc : t b c = 1) :
    Numbered K t := by
  by_cases ac : t a c = 3
  · exact o.hasFour h ab cd ad bc ac
  by_cases bd : t b d = 3
  · exact o.swapAB.swapCD.hasFour h ((h.sym _ o.hb _ o.ha o.ab.symm).trans ab)
      ((h.sym _ o.hd _ o.hc o.cd.symm).trans cd) bc ad bd
  obtain ⟨ac0, _, _, bd0⟩ := o.cross h ab
  have ac' : t a c = 1 ∨ t a c = 2 := by omega
  have bd' : t b d = 1 ∨ t b d = 2 := by omega
  refine ⟨3, _, o.number h ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [ab]
    decide
  · rcases ac' with eq | eq <;> rw [eq] <;> decide
  · rw [ad]
    decide
  · rw [bc]
    decide
  · rcases bd' with eq | eq <;> rw [eq] <;> decide
  · rw [cd]
    decide

theorem Order.two (o : Order K a b c d) (h : Board K t)
    (ab : t a b = 0) (cd : t c d = 0) : Numbered K t := by
  have ba := (h.sym _ o.hb _ o.ha o.ab.symm).trans ab
  have dc := (h.sym _ o.hd _ o.hc o.cd.symm).trans cd
  by_cases ac : t a c = 1
  · by_cases bd : t b d = 1
    · exact o.swapCD.lowPair h ab dc ac bd
    · have bc := (o.swapAB.low h ba).resolve_right bd
      have da := (o.shift.swapAB.low h dc).resolve_right
        (fun eq => bd ((h.sym _ o.hb _ o.hd o.bd).trans eq))
      exact o.lowPair h ab cd ((h.sym _ o.ha _ o.hd o.ad).trans da) bc
  · have ad := (o.low h ab).resolve_left ac
    have cb := (o.shift.low h cd).resolve_left
      (fun eq => ac ((h.sym _ o.ha _ o.hc o.ac).trans eq))
    exact o.lowPair h ab cd ad ((h.sym _ o.hb _ o.hc o.bc).trans cb)

theorem number (h : Board K t) : Numbered K t := by
  by_cases direct : ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ t a b = 0
  · obtain ⟨a, ha, b, hb, ne, ab⟩ := direct
    obtain ⟨c, d, o⟩ := ordered h ha hb ne
    by_cases cd : t c d = 0
    · exact o.two h ab cd
    · exact o.one h ab cd
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < K.card by rw [h.size]; decide)
    obtain ⟨b, hb, ne, ab⟩ := h.low _ ha
    obtain ⟨c, d, o⟩ := ordered h ha hb ne
    exact o.none h ab (fun x hx y hy xy eq => direct ⟨x, hx, y, hy, xy, eq⟩)

end Four.Tiling

/-! A local replacement for every four-clique of the auxiliary graph. -/
namespace Four

/-- The two matchings of direct sides and fixed colour-four markers
leave a low side at each corner. Numbering the corners accordingly
permits a template with at most two nonzero changes to zero markers. -/
theorem tile {V : Type} [DecidableEq V] {K : Finset V} {t : V → V → Fin 4}
    (h : Board K t) (ban : V → V → Color)
    (sym : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ban x y = ban y x) :
    ∃ b c, Patch K t ban b c := by
  obtain ⟨_, _, p⟩ := Tiling.number h
  exact p.paint h ban sym

end Four
