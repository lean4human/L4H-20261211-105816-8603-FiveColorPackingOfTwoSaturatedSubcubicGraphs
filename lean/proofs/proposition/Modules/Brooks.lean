import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-! Elementary properties of a minimal counterexample to the subcubic
case of Brooks' theorem. -/
namespace Four.Brooks
open Finset

variable {V : Type}

def Proper (R : V → V → Prop) (S : Finset V) (c : V → Fin 3) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y

structure Critical (R : V → V → Prop) [DecidableRel R] (S : Finset V) : Prop where
  sym : ∀ x y, R x y → R y x
  irr : ∀ x, ¬ R x x
  deg : ∀ x ∈ S, (S.filter (R x)).card ≤ 3
  nok : ∀ t : Finset V, t ⊆ S → t.card = 4 → ¬ (↑t : Set V).Pairwise R
  small : ∀ t ⊂ S, ∃ c, Proper R t c
  fail : ¬ ∃ c, Proper R S c

variable [DecidableEq V] {R : V → V → Prop} [DecidableRel R] {S A : Finset V}
  {x y z : V} {c : V → Fin 3}

theorem missing (s : Finset (Fin 3)) (lt : s.card < 3) : ∃ i, i ∉ s := by
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin 3)).card by rw [card_univ, Fintype.card_fin]; exact lt)
  exact ⟨i, hi⟩

/-- If a colouring cannot be extended to one more vertex, its
neighbours already display all three colours. -/
theorem Critical.blocked (h : Critical R S) (p : Proper R (A.erase x) c)
    (bad : ∀ g, Proper R A g → (∀ y, y ≠ x → g y = c y) → False) :
    3 ≤ ((A.filter (R x)).image c).card := by
  by_contra! lt
  obtain ⟨d, hd⟩ := missing _ lt
  have avoid (u : V) (hu : u ∈ A) (xu : R x u) : c u ≠ d :=
    fun eq => hd (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, xu⟩, eq⟩)
  apply bad (fun u => if u = x then d else c u) _ (by intro u ne; simp [ne])
  intro u hu v hv uv
  by_cases ux : u = x
  · subst u
    have vx : v ≠ x := fun eq => h.irr _ (eq ▸ uv)
    simpa [vx] using (avoid _ hv uv).symm
  by_cases vx : v = x
  · subst v
    simpa [ux] using avoid _ hu (h.sym _ _ uv)
  simpa [ux, vx] using p u (mem_erase.mpr ⟨ux, hu⟩) v (mem_erase.mpr ⟨vx, hv⟩) uv

theorem Critical.cubic (h : Critical R S) (hx : x ∈ S) : (S.filter (R x)).card = 3 := by
  obtain ⟨c, hc⟩ := h.small _ (erase_ssubset hx)
  have le := h.blocked hc (fun g pg _ => h.fail ⟨g, pg⟩)
  exact (h.deg _ hx).antisymm (le.trans card_image_le)

/-- Any nonempty part of S with two specified vertices outside it
has an edge to the outside avoiding either specified vertex. -/
theorem Critical.escape (h : Critical R S) (sub : A ⊆ S) (nonempty : A.Nonempty)
    (zs : z ∈ S) (za : z ∉ A) (xa : x ∉ A) (xs : x ∈ S) (xz : x ≠ z) :
    ∃ u ∈ A, ∃ v ∈ S, v ∉ A ∧ v ≠ z ∧ R u v := by
  by_contra! halt
  have left : insert z A ⊂ S := (ssubset_iff_of_subset (insert_subset zs sub)).mpr
    ⟨x, xs, fun hx => (mem_insert.mp hx).elim xz xa⟩
  obtain ⟨a, ha⟩ := nonempty
  have right : S \ A ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
    ⟨a, sub ha, fun hx => (mem_sdiff.mp hx).2 ha⟩
  obtain ⟨c, pc⟩ := h.small _ left
  obtain ⟨d, pd⟩ := h.small _ right
  let e := Equiv.swap (c z) (d z)
  let g (u : V) := if u ∈ A then e (c u) else d u
  have onA (u : V) (hu : u ∈ insert z A) : g u = e (c u) := by
    rcases mem_insert.mp hu with rfl | hu
    · simp [g, za, e]
    · simp [g, hu]
  have side (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ S) (uv : R u v) : g u ≠ g v := by
    have vi : v ∈ insert z A := by
      by_contra out
      exact halt u hu v hv (fun va => out (mem_insert_of_mem va))
        (fun vz => out (mem_insert.mpr (.inl vz))) uv
    have ui : u ∈ insert z A := mem_insert_of_mem hu
    rw [onA u ui, onA v vi]
    exact fun eq => pc u ui v vi uv (e.injective eq)
  apply h.fail
  refine ⟨g, ?_⟩
  intro u hu v hv uv
  by_cases ua : u ∈ A
  · exact side _ ua _ hv uv
  by_cases va : v ∈ A
  · exact (side _ va _ hu (h.sym _ _ uv)).symm
  simpa [g, ua, va] using pd u (mem_sdiff.mpr ⟨hu, ua⟩) v (mem_sdiff.mpr ⟨hv, va⟩) uv

end Four.Brooks

/-! Fix two nonadjacent vertices that are to receive the same colour.
A minimal obstruction is closed away from those vertices and cannot
contain any common neighbour. -/
namespace Four.Brooks
open Finset

variable {V : Type} {R : V → V → Prop} {S U : Finset V} {x z : V}

structure Force (R : V → V → Prop) (S : Finset V) (x z : V) (U : Finset V) : Prop where
  sub : U ⊆ S
  left : x ∈ U
  right : z ∈ U
  bad : ¬ ∃ c, Proper R U c ∧ c x = c z
  closed : ∀ u ∈ U, u ≠ x → u ≠ z → ∀ v ∈ S, R u v → v ∈ U
  avoids : ∀ u ∈ U, R x u → R z u → False

variable [DecidableEq V] [DecidableRel R]

theorem Critical.force (h : Critical R S) (xs : x ∈ S) (zs : z ∈ S) (xz : x ≠ z) :
    ∃ U, Force R S x z U := by
  classical
  let bad (A : Finset V) := x ∈ A ∧ z ∈ A ∧ ¬ ∃ c, Proper R A c ∧ c x = c z
  let F := S.powerset.filter bad
  have sf : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), xs, zs,
    fun ⟨c, p, _⟩ => h.fail ⟨c, p⟩⟩
  obtain ⟨U, uf, least⟩ := exists_min_image F Finset.card ⟨_, sf⟩
  obtain ⟨us, xu, zu, fail⟩ := mem_filter.mp uf
  have sub := mem_powerset.mp us
  have tight {u : V} (hu : u ∈ U) (ux : u ≠ x) (uz : u ≠ z) :
      U.filter (R u) = S.filter (R u) ∧ ¬(R u x ∧ R u z) := by
    have ok : ∃ c, Proper R (U.erase u) c ∧ c x = c z := by
      by_contra nope
      have smaller : U.erase u ∈ F := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), mem_erase.mpr ⟨ux.symm, xu⟩,
          mem_erase.mpr ⟨uz.symm, zu⟩, nope⟩
      exact (card_lt_card (erase_ssubset hu)).not_ge (least _ smaller)
    obtain ⟨c, p, eq⟩ := ok
    have le := h.blocked p (fun g pg same => fail
      ⟨g, pg, (same x ux.symm).trans (eq.trans (same z uz.symm).symm)⟩)
    have bound := h.deg _ (sub hu)
    have inc : U.filter (R u) ⊆ S.filter (R u) := filter_subset_filter _ sub
    have matchN := eq_of_subset_of_card_le inc (bound.trans (le.trans card_image_le))
    have inj : Set.InjOn c ↑(U.filter (R u)) :=
      card_image_iff.mp (card_image_le.antisymm (((card_le_card inc).trans bound).trans le))
    exact ⟨matchN, fun pair => xz (inj (mem_filter.mpr ⟨xu, pair.1⟩)
      (mem_filter.mpr ⟨zu, pair.2⟩) eq)⟩
  refine ⟨U, sub, xu, zu, fail, ?_, ?_⟩
  · intro u hu ux uz v hv uv
    have vn : v ∈ S.filter (R u) := mem_filter.mpr ⟨hv, uv⟩
    rw [← (tight hu ux uz).1] at vn
    exact (mem_filter.mp vn).1
  · intro u hu xu' zu'
    exact (tight hu (fun eq => h.irr _ (eq ▸ xu')) (fun eq => h.irr _ (eq ▸ zu'))).2
      ⟨h.sym _ _ xu', h.sym _ _ zu'⟩

/-- The obstruction contains a vertex other than the two prescribed ones. -/
theorem Force.extra (p : Force R S x z U) (h : Critical R S) (no : ¬ R x z) :
    ∃ u ∈ U, u ≠ x ∧ u ≠ z := by
  by_contra! none
  have split (u : V) (hu : u ∈ U) : u = x ∨ u = z :=
    or_iff_not_imp_left.mpr (none _ hu)
  apply p.bad
  refine ⟨fun _ => 0, ?_, rfl⟩
  intro u hu v hv uv
  rcases split _ hu with rfl | rfl <;> rcases split _ hv with rfl | rfl
  · exact (h.irr _ uv).elim
  · exact (no uv).elim
  · exact (no (h.sym _ _ uv)).elim
  · exact (h.irr _ uv).elim

/-- If each prescribed vertex has at most one neighbour in U, a colour
unused on these at most two neighbours can be used at both vertices. -/
theorem Force.impossible (p : Force R S x z U) (h : Critical R S) (no : ¬ R x z)
    (fx : (U.filter (R x)).card ≤ 1) (fz : (U.filter (R z)).card ≤ 1) : False := by
  let A := U \ {x, z}
  have sub : A ⊂ S := (ssubset_iff_of_subset (sdiff_subset.trans p.sub)).mpr
    ⟨x, p.sub p.left, fun hx => (mem_sdiff.mp hx).2 (mem_insert_self _ _)⟩
  obtain ⟨c, pc⟩ := h.small _ sub
  have lt : ((U.filter (R x) ∪ U.filter (R z)).image c).card < 3 :=
    lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) (by omega)
  obtain ⟨d, hd⟩ := missing _ lt
  let g (u : V) := if u ∈ A then c u else d
  have split {u : V} (hu : u ∈ U) (out : u ∉ A) : u = x ∨ u = z := by
    simpa only [A, mem_sdiff, hu, true_and, mem_insert, mem_singleton, not_not] using out
  have side {u v : V} (hu : u ∈ U) (hv : v ∈ U) (uv : R u v) (out : u ∉ A) :
      g u ≠ g v := by
    have va : v ∈ A := by
      by_contra vo
      rcases split hu out with rfl | rfl <;> rcases split hv vo with rfl | rfl
      · exact h.irr _ uv
      · exact no uv
      · exact no (h.sym _ _ uv)
      · exact h.irr _ uv
    have vn : v ∈ U.filter (R x) ∪ U.filter (R z) := by
      rcases split hu out with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, uv⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, uv⟩)
    have ne : d ≠ c v := fun eq => hd (mem_image.mpr ⟨v, vn, eq.symm⟩)
    simpa [g, out, va] using ne
  apply p.bad
  refine ⟨g, ?_, by simp [g, A]⟩
  intro u hu v hv uv
  by_cases ua : u ∈ A
  · by_cases va : v ∈ A
    · simpa [g, ua, va] using pc _ ua _ va uv
    · exact (side hv hu (h.sym _ _ uv) va).symm
  · exact side hu hv uv ua

end Four.Brooks

/-! Choose two nonadjacent vertices with a common neighbour so that
their deletion leaves as large a connected set as possible. -/
namespace Four.Brooks
open Finset
variable {V : Type} {R : V → V → Prop} {S C : Finset V} {x z : V}

structure Region (R : V → V → Prop) (C : Finset V) : Prop where
  nonempty : C.Nonempty
  connected : ∀ A ⊆ C, A.Nonempty →
    (∀ u ∈ A, ∀ v ∈ C, R u v → v ∈ A) → C ⊆ A

structure Candidate (R : V → V → Prop) (S C : Finset V) (x z : V) : Prop where
  region : Region R C
  sub : C ⊆ S
  xs : x ∈ S
  zs : z ∈ S
  xc : x ∉ C
  zc : z ∉ C
  ne : x ≠ z
  no : ¬ R x z
  common : ∃ y ∈ S, R x y ∧ R z y

def Maximal (R : V → V → Prop) (S C : Finset V) : Prop :=
  ∀ A x z, Candidate R S A x z → A.card ≤ C.card

variable [DecidableEq V] [DecidableRel R]

omit [DecidableEq V] in
theorem Region.singleton (R : V → V → Prop) (x : V) : Region R {x} := by
  refine ⟨⟨x, mem_singleton_self x⟩, ?_⟩
  rintro A sub ⟨a, ha⟩ _
  have eq := mem_singleton.mp (sub ha)
  exact singleton_subset_iff.mpr (eq ▸ ha)

theorem Region.grow (p : Region R C) (h : Critical R S)
    (touch : ∃ u ∈ C, R u z) : Region R (insert z C) := by
  obtain ⟨u, hu, uz⟩ := touch
  refine ⟨⟨z, mem_insert_self _ _⟩, ?_⟩
  intro A sub ne cl
  have nz : (A ∩ C).Nonempty := by
    obtain ⟨v, hv⟩ := ne
    rcases mem_insert.mp (sub hv) with vz | vc
    · subst v
      exact ⟨u, mem_inter.mpr ⟨cl _ hv _ (mem_insert_of_mem hu) (h.sym _ _ uz), hu⟩⟩
    · exact ⟨v, mem_inter.mpr ⟨hv, vc⟩⟩
  have inc : C ⊆ A ∩ C := p.connected _ inter_subset_right nz (by
    intro a ha b hb ab
    exact mem_inter.mpr ⟨cl _ (mem_inter.mp ha).1 _ (mem_insert_of_mem hb) ab, hb⟩)
  have ca : C ⊆ A := inc.trans inter_subset_left
  exact insert_subset (cl _ (ca hu) _ (mem_insert_self _ _) uz) ca

/-- If every pair in a neighbourhood were adjacent, its closed
neighbourhood would be a four-clique. -/
theorem Critical.start (h : Critical R S) : ∃ C x z, Candidate R S C x z := by
  have nonempty : S.Nonempty := by
    by_contra! hs
    exact h.fail ⟨fun _ => 0, by simp [Proper, hs]⟩
  obtain ⟨v, hv⟩ := nonempty
  let N := S.filter (R v)
  have sub : insert v N ⊆ S := insert_subset hv (filter_subset _ _)
  have size : (insert v N).card = 4 := by
    have vn : v ∉ N := fun nv => h.irr _ (mem_filter.mp nv).2
    rw [card_insert_of_notMem vn, show N.card = 3 from h.cubic hv]
  have pick : ∃ x ∈ N, ∃ z ∈ N, x ≠ z ∧ ¬ R x z := by
    by_contra! clique
    apply h.nok _ sub size
    intro x hx z hz ne
    rcases mem_insert.mp hx with xv | xn
    · subst x
      have nz := (mem_insert.mp hz).resolve_left ne.symm
      exact (mem_filter.mp nz).2
    · rcases mem_insert.mp hz with zv | zn
      · subst z
        exact h.sym _ _ (mem_filter.mp xn).2
      · exact clique x xn z zn ne
  obtain ⟨x, xn, z, zn, ne, no⟩ := pick
  obtain ⟨xs, vx⟩ := mem_filter.mp xn
  obtain ⟨zs, vz⟩ := mem_filter.mp zn
  exact ⟨{v}, x, z, Region.singleton _ _, singleton_subset_iff.mpr hv, xs, zs,
    fun hx => h.irr v ((mem_singleton.mp hx) ▸ vx),
    fun hz => h.irr v ((mem_singleton.mp hz) ▸ vz),
    ne, no, v, hv, h.sym _ _ vx, h.sym _ _ vz⟩

theorem Critical.best (h : Critical R S) :
    ∃ C x z, Candidate R S C x z ∧ Maximal R S C := by
  classical
  let F := S.powerset.filter (fun A => ∃ x z, Candidate R S A x z)
  obtain ⟨C, x, z, c⟩ := h.start
  have cf : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr c.sub, x, z, c⟩
  obtain ⟨A, af, maximal⟩ := exists_max_image F Finset.card ⟨_, cf⟩
  obtain ⟨x, z, p⟩ := (mem_filter.mp af).2
  exact ⟨A, x, z, p, fun U u v q =>
    maximal U (mem_filter.mpr ⟨mem_powerset.mpr q.sub, u, v, q⟩)⟩

omit [DecidableEq V] in
theorem Candidate.swap (p : Candidate R S C x z) (h : Critical R S) :
    Candidate R S C z x := by
  obtain ⟨v, hv, xv, zv⟩ := p.common
  exact ⟨p.region, p.sub, p.zs, p.xs, p.zc, p.xc, p.ne.symm,
    fun zx => p.no (h.sym _ _ zx), v, hv, zv, xv⟩

end Four.Brooks

/-! If another part remains after deleting x and z, every vertex in it
must be adjacent to both x and z. Otherwise changing one deleted vertex
would enlarge the connected set. -/
namespace Four.Brooks
open Finset
variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R]
  {S C U : Finset V} {x z u v : V}

def Away (S C : Finset V) (x z u : V) : Prop :=
  u ∈ S ∧ u ∉ C ∧ u ≠ x ∧ u ≠ z

/-- If all remaining vertices were connected, the obstruction with x
and z prescribed equal would contain every common neighbour. -/
theorem Candidate.away (p : Candidate R S C x z) (h : Critical R S) (q : Force R S x z U) :
    ∃ u, Away S C x z u := by
  by_contra none
  have inC {u : V} (hs : u ∈ S) (ux : u ≠ x) (uz : u ≠ z) : u ∈ C := by
    by_contra out
    exact none ⟨u, hs, out, ux, uz⟩
  obtain ⟨u, hu, ux, uz⟩ := q.extra h p.no
  have cl : C ⊆ U ∩ C := by
    apply p.region.connected _ inter_subset_right
      ⟨u, mem_inter.mpr ⟨hu, inC (q.sub hu) ux uz⟩⟩
    intro a ha b hb ab
    obtain ⟨au, ac⟩ := mem_inter.mp ha
    have ax : a ≠ x := fun eq => p.xc (eq ▸ ac)
    have az : a ≠ z := fun eq => p.zc (eq ▸ ac)
    exact mem_inter.mpr ⟨q.closed _ au ax az _ (p.sub hb) ab, hb⟩
  obtain ⟨y, ys, xy, zy⟩ := p.common
  have yc := inC ys (fun eq => h.irr _ (eq ▸ xy)) (fun eq => h.irr _ (eq ▸ zy))
  exact q.avoids y (mem_inter.mp (cl yc)).1 xy zy

theorem Candidate.separated (p : Candidate R S C x z) (h : Critical R S)
    (m : Maximal R S C) (far : Away S C x z u) (vc : v ∈ C) (vu : R v u) : False := by
  obtain ⟨us, uc, ux, uz⟩ := far
  have le := m (insert u C) x z
    ⟨p.region.grow h ⟨v, vc, vu⟩, insert_subset us p.sub, p.xs, p.zs,
      fun hx => (mem_insert.mp hx).elim ux.symm p.xc,
      fun hz => (mem_insert.mp hz).elim uz.symm p.zc,
      p.ne, p.no, p.common⟩
  rw [card_insert_of_notMem uc] at le
  omega

theorem Candidate.touch (p : Candidate R S C x z) (h : Critical R S) (m : Maximal R S C) :
    ∃ w ∈ C, R w z := by
  obtain ⟨w, wc, v, vs, vc, vx, wv⟩ :=
    h.escape p.sub p.region.nonempty p.xs p.xc p.zc p.zs p.ne.symm
  by_cases vz : v = z
  · exact ⟨w, wc, vz ▸ wv⟩
  · exact (p.separated h m ⟨vs, vc, vx, vz⟩ wc wv).elim

theorem Candidate.link (p : Candidate R S C x z) (h : Critical R S)
    (m : Maximal R S C) (far : Away S C x z u) : R x u := by
  classical
  by_contra no
  let D := S.filter (fun v => v ∉ C ∧ v ≠ x ∧ v ≠ z ∧ ¬ R x v)
  have xd : x ∉ D := fun hx => (mem_filter.mp hx).2.2.1 rfl
  have zd : z ∉ D := fun hz => (mem_filter.mp hz).2.2.2.1 rfl
  obtain ⟨us, uc, ux, uz⟩ := far
  have ud : u ∈ D := mem_filter.mpr ⟨us, uc, ux, uz, no⟩
  obtain ⟨a, ad, b, bs, bd, bz, ab⟩ :=
    h.escape (filter_subset _ _) ⟨u, ud⟩ p.zs zd xd p.xs p.ne
  obtain ⟨as', ac, ax, az, na⟩ := mem_filter.mp ad
  have bc : b ∉ C := fun bc =>
    p.separated h m ⟨as', ac, ax, az⟩ bc (h.sym _ _ ab)
  have bx : b ≠ x := fun eq => na (eq ▸ h.sym _ _ ab)
  have xb : R x b := by
    by_contra out
    exact bd (mem_filter.mpr ⟨bs, bc, bx, bz, out⟩)
  have le := m (insert z C) x a
    ⟨p.region.grow h (p.touch h m), insert_subset p.zs p.sub, p.xs, as',
      fun hx => (mem_insert.mp hx).elim p.ne p.xc,
      fun ha => (mem_insert.mp ha).elim az ac, ax.symm, na, b, bs, xb, ab⟩
  rw [card_insert_of_notMem p.zc] at le
  omega

theorem Candidate.two (p : Candidate R S C x z) (h : Critical R S)
    (m : Maximal R S C) (far : Away S C x z u) :
    ∃ v, Away S C x z v ∧ v ≠ u := by
  have lt : ({x, z} : Finset V).card < (S.filter (R u)).card := by
    rw [card_pair p.ne, h.cubic far.1]
    decide
  obtain ⟨v, hv, out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨vs, uv⟩ := mem_filter.mp hv
  have vc : v ∉ C := fun vc => p.separated h m far vc (h.sym _ _ uv)
  exact ⟨v, ⟨vs, vc, fun eq => out (mem_insert.mpr (.inl eq)),
    fun eq => out (mem_insert_of_mem (mem_singleton.mpr eq))⟩, fun eq => h.irr _ (eq ▸ uv)⟩

end Four.Brooks

/-! A finite-set version of Brooks' three-colouring theorem. -/
namespace Four.Brooks
open Finset
variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R]
  {S U : Finset V} {x : V}

/-- Two neighbours excluded from U leave room for at most one in U. -/
private theorem remaining (h : Critical R S) (sub : U ⊆ S) (xs : x ∈ S)
    {u v : V} (ne : v ≠ u) (us : u ∈ S) (vs : v ∈ S) (xu : R x u) (xv : R x v)
    (outU : u ∉ U) (outV : v ∉ U) : (U.filter (R x)).card ≤ 1 := by
  have le : U.filter (R x) ⊆ ((S.filter (R x)).erase u).erase v := by
    intro y hy
    obtain ⟨yu, xy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outV (eq ▸ yu), mem_erase.mpr
      ⟨fun eq => outU (eq ▸ yu), mem_filter.mpr ⟨sub yu, xy⟩⟩⟩
  apply (card_le_card le).trans
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne, mem_filter.mpr ⟨vs, xv⟩⟩),
    card_erase_of_mem (mem_filter.mpr ⟨us, xu⟩), h.cubic xs]

theorem Critical.impossible (h : Critical R S) : False := by
  obtain ⟨C, x, z, p, maximal⟩ := h.best
  obtain ⟨U, q⟩ := h.force p.xs p.zs p.ne
  obtain ⟨u, far⟩ := p.away h q
  obtain ⟨v, far', ne⟩ := p.two h maximal far
  have both {w : V} (hw : Away S C x z w) : R x w ∧ R z w :=
    ⟨p.link h maximal hw, (p.swap h).link h maximal
      ⟨hw.1, hw.2.1, hw.2.2.2, hw.2.2.1⟩⟩
  obtain ⟨xu, zu⟩ := both far
  obtain ⟨xv, zv⟩ := both far'
  have outU : u ∉ U := fun hu => q.avoids _ hu xu zu
  have outV : v ∉ U := fun hv => q.avoids _ hv xv zv
  exact q.impossible h p.no
    (remaining h q.sub p.xs ne far.1 far'.1 xu xv outU outV)
    (remaining h q.sub p.zs ne far.1 far'.1 zu zv outU outV)

end Four.Brooks

namespace Four
open Finset

/-- A subcubic graph with no four-clique admits a proper three-colouring.
Only the vertices in S and the relation restricted to S matter. -/
theorem brooks {V : Type} [DecidableEq V] (S : Finset V)
    (R : V → V → Prop) [DecidableRel R] (sym : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (deg : ∀ x ∈ S, (S.filter (R x)).card ≤ 3)
    (nok : ∀ t : Finset V, t ⊆ S → t.card = 4 → ¬ (↑t : Set V).Pairwise R) :
    ∃ c : V → Fin 3, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  change ∃ c, Brooks.Proper R S c
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra fail
    apply Brooks.Critical.impossible (R := R) (S := S)
    refine ⟨sym, irr, deg, nok, ?_, fail⟩
    intro A sub
    apply ih A sub
    · exact fun x hx => (card_le_card (filter_subset_filter _ sub.1)).trans (deg _ (sub.1 hx))
    · exact fun t ta => nok t (ta.trans sub.1)

end Four
