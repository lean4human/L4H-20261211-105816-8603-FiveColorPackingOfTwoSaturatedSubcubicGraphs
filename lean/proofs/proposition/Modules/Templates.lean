import Structure

/-! Four templates for repairing a four-clique. Its corners are numbered
zero through three. In template zero no side is direct. Template one
has just the direct side 01. Templates two and three have direct sides
01 and 23, with a colour-four marker present only in template two. -/
namespace Four.Tiling

def side (i j a b : Fin 4) : Bool := (i == a && j == b) || (i == b && j == a)

/-- Permitted side labels in the chosen numbering. -/
def allowed (k i j w : Fin 4) : Bool :=
  if side i j 0 1 then if k == 0 then w == 1 else w == 0
  else if side i j 2 3 then if k < 2 then w != 0 else w == 0
  else if k < 2 then w != 0
  else if side i j 0 3 || side i j 1 2 then w == 1
  else if k == 2 then if side i j 0 2 then w == 3 else w != 0
  else w == 1 || w == 2

def corner (k i : Fin 4) : Color :=
  if i == 0 then 0 else if i == 1 then 1
  else if i == 2 then if k < 2 then 2 else 0
  else if k < 2 then 3 else 2

def delta (k : Fin 4) : Color := if k == 0 then 1 else 2

/-- The colour seen from corner i along the side towards j. Direct
sides see the opposite corner. Overrides for old colour-four markers
will be made afterwards. -/
def raw (k i j : Fin 4) : Color :=
  if side i j 0 1 then if k == 0 then 2 else corner k j
  else if side i j 2 3 then if k < 2 then 0 else corner k j
  else if side i j 0 2 then if k == 2 then 4 else 3
  else if k < 2 then if side i j 0 3 then delta k else 0
  else if side i j 0 3 || side i j 1 2 then if k == 2 then 3 else 4
  else 0

def showSide (k i j w : Fin 4) : Color := if w == 3 then 4 else raw k i j

/- Small local checks on the four templates. -/
theorem allowed_rev (k i j w : Fin 4) : allowed k i j w = allowed k j i w := by
  revert k i j w
  decide

theorem corner_diff (k i j : Fin 4) (ij : i ≠ j) (nz : corner k i ≠ 0) :
    corner k i ≠ corner k j := by
  revert k i j
  decide

theorem corner_not_four (k i : Fin 4) : corner k i ≠ 4 := by
  revert k i
  decide

theorem edge_ok (k i j w : Fin 4) (ij : i ≠ j) (ok : allowed k i j w) :
    corner k i ≠ showSide k i j w := by
  revert k i j w
  decide

theorem direct_ok (k i j : Fin 4) (ij : i ≠ j) (ok : allowed k i j 0) :
    showSide k i j 0 = corner k j := by
  revert k i j
  decide

theorem symmetric (k i j w : Fin 4) (ij : i ≠ j) (ok : allowed k i j w) (nz : w ≠ 0) :
    showSide k i j w = showSide k j i w := by
  revert k i j w
  decide

theorem raw_distinct (k i j l : Fin 4) (ij : i ≠ j) (il : i ≠ l)
    (nz : raw k i j ≠ 0) (eq : raw k i j = raw k i l) : j = l := by
  revert k i j l
  decide

theorem special_only (k i j w : Fin 4) (ij : i ≠ j) (ok : allowed k i j w)
    (eq : showSide k i j w = 4) : k = 3 ∨ w = 3 := by
  revert k i j w
  decide

theorem no_special (i j : Fin 4) (ij : i ≠ j) : allowed 3 i j 3 = false := by
  revert i j
  decide

theorem moves (k i j : Fin 4) (ij : i ≠ j) (ok : allowed k i j 2)
    (nz : showSide k i j 2 ≠ 0) :
    ((i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧ showSide k i j 2 = 3) ∨
    ((i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0) ∧ showSide k i j 2 = delta k) := by
  revert k i j
  decide

theorem moved_not_four (k i j : Fin 4) (ij : i ≠ j) (ok : allowed k i j 2) :
    showSide k i j 2 ≠ 4 := by
  revert k i j
  decide

end Four.Tiling

/-! Template moves occur only on sides 02 and 03. They have different
colours. A cyclic permutation of the three ordinary colours can avoid
the two prescribed forbidden colours simultaneously. -/
namespace Four.Tiling

def turn (p : Fin 3) (j : Color) : Color :=
  if j == 0 || j == 4 then j
  else if p == 0 then j
  else if p == 1 then if j == 3 then 1 else j + 1
  else if j == 1 then 3 else j - 1

theorem turn_zero (p : Fin 3) : turn p 0 = 0 := by
  revert p
  decide

theorem turn_four (p : Fin 3) : turn p 4 = 4 := by
  revert p
  decide

theorem turn_injective (p : Fin 3) : Function.Injective (turn p) := by
  intro a b eq
  revert p a b
  decide

theorem turn_nz (p : Fin 3) (j : Color) (h : turn p j ≠ 0) : j ≠ 0 :=
  fun eq => h (by rw [eq, turn_zero])

theorem turn_ne_four (p : Fin 3) (j : Color) (h : j ≠ 4) : turn p j ≠ 4 :=
  fun eq => h (turn_injective p (eq.trans (turn_four p).symm))

theorem delta_ne (k : Fin 4) : delta k ≠ 3 := by
  revert k
  decide

theorem safe_turn (k : Fin 4) (a b : Color) :
    ∃ p, turn p 3 ≠ a ∧ turn p (delta k) ≠ b := by
  revert k a b
  decide

variable {V : Type} {K : Finset V} {t : V → V → Fin 4}

/-- A compatible numbering for one of the four templates. -/
structure Numbering (K : Finset V) (t : V → V → Fin 4) (k : Fin 4) (r : V → Fin 4) : Prop where
  injective : Set.InjOn r ↑K
  onto : ∀ i, ∃ x ∈ K, r x = i
  valid : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → allowed k (r x) (r y) (t x y)

variable {k : Fin 4} {r : V → Fin 4} {x y z : V}

theorem Numbering.ne (p : Numbering K t k r) (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y) :
    r x ≠ r y := fun eq => xy (p.injective hx hy eq)

theorem Numbering.side_pair (p : Numbering K t k r) (h : Board K t)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (xy : x ≠ y) (xz : x ≠ z)
    (nz : showSide k (r x) (r y) (t x y) ≠ 0)
    (eq : showSide k (r x) (r y) (t x y) = showSide k (r x) (r z) (t x z)) : y = z := by
  have ij := p.ne hx hy xy
  have il := p.ne hx hz xz
  have ok := p.valid _ hx _ hy xy
  have ok' := p.valid _ hx _ hz xz
  by_cases ty : t x y = 3
  · have other : showSide k (r x) (r z) (t x z) = 4 := eq.symm.trans (by rw [ty]; rfl)
    rcases special_only _ _ _ _ il ok' other with kn | tz
    · rw [kn, ty, no_special _ _ ij] at ok
      contradiction
    · exact h.special _ hx _ hy _ hz xy xz ty tz
  by_cases tz : t x z = 3
  · have other : showSide k (r x) (r y) (t x y) = 4 := eq.trans (by rw [tz]; rfl)
    rcases special_only _ _ _ _ ij ok other with kn | bad
    · rw [kn, tz, no_special _ _ il] at ok'
      contradiction
    · exact (ty bad).elim
  simp [showSide, ty, tz] at nz eq
  exact p.injective hy hz (raw_distinct _ _ _ _ ij il nz eq)

end Four.Tiling

/-! Apply a numbered template, respecting all precoloured sides. -/
namespace Four.Tiling

variable {V : Type} {K : Finset V} {t : V → V → Fin 4}
  {k : Fin 4} {r : V → Fin 4} {x y u v : V}

private def Same (x y u v : V) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private theorem Same.meet {z w : V} (one : Same x y u v) (two : Same z w u v) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  rcases one with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem Numbering.identify (p : Numbering K t k r)
    (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K) {i j : Fin 4}
    (ri : r u = i) (rj : r v = j)
    (side : r x = i ∧ r y = j ∨ r x = j ∧ r y = i) :
    Same x y u v := by
  rcases side with ⟨e, f⟩ | ⟨e, f⟩
  · exact .inl ⟨p.injective hx hu (e.trans ri.symm), p.injective hy hv (f.trans rj.symm)⟩
  · exact .inr ⟨p.injective hx hv (e.trans rj.symm), p.injective hy hu (f.trans ri.symm)⟩

theorem Numbering.paint (p : Numbering K t k r) (h : Board K t) (ban : V → V → Color)
    (sym : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ban x y = ban y x) :
    ∃ b c, Patch K t ban b c := by
  obtain ⟨A, ha, ra⟩ := p.onto 0
  obtain ⟨C, hc, rc⟩ := p.onto 2
  obtain ⟨D, hd, rd⟩ := p.onto 3
  obtain ⟨q, qac, qad⟩ := safe_turn k (ban A C) (ban A D)
  let m (x y : V) := showSide k (r x) (r y) (t x y)
  have moved {x y : V} (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y)
      (ty : t x y = 2) (nz : turn q (m x y) ≠ 0) :
      (Same x y A C ∧ m x y = 3) ∨ (Same x y A D ∧ m x y = delta k) := by
    have ok := p.valid _ hx _ hy xy
    have nonzero := turn_nz q (m x y) nz
    unfold m at nonzero ⊢
    rw [ty] at ok nonzero ⊢
    rcases moves _ _ _ (p.ne hx hy xy) ok nonzero with ⟨s, eq⟩ | ⟨s, eq⟩
    · exact .inl ⟨p.identify hx hy ha hc ra rc s, eq⟩
    · exact .inr ⟨p.identify hx hy ha hd ra rd s, eq⟩
  have label {x y u v : V} (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y)
      (s : Same x y u v) : ban x y = ban u v := by
    rcases s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact sym _ hx _ hy xy
  refine ⟨fun x y => turn q (m x y), fun x => turn q (corner k (r x)), ?_⟩
  constructor
  · intro x hx y hy xy nz eq
    exact corner_diff _ _ _ (p.ne hx hy xy) (turn_nz _ _ nz) (turn_injective q eq)
  · intro x hx y hy xy eq
    exact edge_ok _ _ _ _ (p.ne hx hy xy) (p.valid _ hx _ hy xy) (turn_injective q eq)
  · intro x hx y hy z hz xy xz nz eq
    exact p.side_pair h hx hy hz xy xz (turn_nz _ _ nz) (turn_injective q eq)
  · intro x hx y hy xy ty
    have ok := p.valid _ hx _ hy xy
    unfold m
    rw [ty] at ok ⊢
    rw [direct_ok _ _ _ (p.ne hx hy xy) ok]
  · intro x hx y hy xy ne
    unfold m
    rw [symmetric _ _ _ _ (p.ne hx hy xy) (p.valid _ hx _ hy xy) ne, h.sym _ hx _ hy xy]
  · intro x hx y hy xy ty
    unfold m
    rw [ty]
    exact turn_four q
  · intro x hx y hy xy ty
    refine ⟨turn_ne_four _ _ (corner_not_four _ _), turn_ne_four _ _ ?_, ?_⟩
    · have ok := p.valid _ hx _ hy xy
      unfold m
      rw [ty] at ok ⊢
      exact moved_not_four _ _ _ (p.ne hx hy xy) ok
    · intro nz
      rcases moved hx hy xy ty nz with ⟨s, eq⟩ | ⟨s, eq⟩
      · rwa [eq, label hx hy xy s]
      · rwa [eq, label hx hy xy s]
  · intro x hx y hy u hu v hv xy uv ty tv nz eq
    have nz' : turn q (m u v) ≠ 0 := eq ▸ nz
    have same := turn_injective q eq
    rcases moved hx hy xy ty nz with ⟨s, se⟩ | ⟨s, se⟩ <;>
      rcases moved hu hv uv tv nz' with ⟨w, we⟩ | ⟨w, we⟩
    · exact s.meet w
    · exact (delta_ne k (we.symm.trans (same.symm.trans se))).elim
    · exact (delta_ne k (se.symm.trans (same.trans we))).elim
    · exact s.meet w

end Four.Tiling
