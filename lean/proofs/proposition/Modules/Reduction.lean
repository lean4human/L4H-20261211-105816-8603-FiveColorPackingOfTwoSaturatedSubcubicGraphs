import Structure
import Mathlib.Tactic.Push
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Work on induced finite subsets. Both endpoints and the common
neighbour in a two-step conflict must lie in the subset. -/

namespace Four.Reduction
open Finset
variable {V : Type}

structure Safe (R : V → V → Prop) (S : Finset V) (c : V → Color) : Prop where
  edge : ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y
  pair : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x z → R y z → c x ≠ 0 → c x = c y → x = y

structure Bounds (R : V → V → Prop) [DecidableRel R] (S : Finset V) : Prop where
  sym : ∀ {x y}, R x y → R y x
  irr : ∀ {x}, ¬ R x x
  deg : ∀ x ∈ S, (S.filter (R x)).card ≤ 3
  thin : ∀ x ∈ S, (S.filter (R x)).card = 3 →
    ((S.filter (R x)).filter (fun y => (S.filter (R y)).card = 3)).card ≤ 2

/-- The extra checks required when restoring one of the deleted vertices. -/
structure Extra (R : V → V → Prop) (S A : Finset V) (g : V → Color) (u : V) : Prop where
  alone : ∀ x ∈ A, ∀ y ∈ A, R u x → R u y → x = y
  edge : ∀ v ∈ S, R u v → g u ≠ g v
  pair : ∀ v ∈ S, ∀ z ∈ S, R u z → R v z → g u ≠ 0 → g u = g v → u = v

variable {R : V → V → Prop} {S A : Finset V} {c g : V → Color} {x y u : V}

theorem Safe.extend (p : Safe R A c) (sym : ∀ {x y}, R x y → R y x)
    (keep : ∀ x ∈ A, g x = c x) (add : ∀ u ∈ S, u ∉ A → Extra R S A g u) :
    Safe R S g := by
  constructor
  · intro x hx y hy xy
    by_cases xa : x ∈ A
    · by_cases ya : y ∈ A
      · rw [keep _ xa, keep _ ya]
        exact p.edge _ xa _ ya xy
      · exact ((add _ hy ya).edge _ hx (sym xy)).symm
    · exact (add _ hx xa).edge _ hy xy
  · intro x hx y hy z hz xz yz nz eq
    by_cases xa : x ∈ A
    · by_cases ya : y ∈ A
      · by_cases za : z ∈ A
        · rw [keep _ xa, keep _ ya] at eq
          rw [keep _ xa] at nz
          exact p.pair _ xa _ ya _ za xz yz nz eq
        · exact (add _ hz za).alone _ xa _ ya (sym xz) (sym yz)
      · exact ((add _ hy ya).pair _ hx _ hz yz xz (eq ▸ nz) eq.symm).symm
    · exact (add _ hx xa).pair _ hy _ hz xz yz nz eq

theorem fresh (D : Finset Color) (le : D.card ≤ 4) : ∃ j : Color, j ∉ D := by
  have lt : D.card < (univ : Finset Color).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, ne⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨_, ne⟩

variable [DecidableRel R]

theorem Bounds.sub (h : Bounds R S) (sub : A ⊆ S) : Bounds R A := by
  have mono (x : V) : A.filter (R x) ⊆ S.filter (R x) := filter_subset_filter _ sub
  have high {x : V} (xa : x ∈ A) (dx : (A.filter (R x)).card = 3) :
      (S.filter (R x)).card = 3 :=
    (h.deg _ (sub xa)).antisymm (dx ▸ card_le_card (mono x))
  refine ⟨h.sym, h.irr, fun x xa => (card_le_card (mono x)).trans (h.deg _ (sub xa)), ?_⟩
  intro x xa dx
  apply le_trans _ (h.thin x (sub xa) (high xa dx))
  apply card_le_card
  intro y hy
  obtain ⟨yn, dy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mono x yn, high (mem_filter.mp yn).1 dy⟩

/-- Once a neighbour of x is deleted, at most two old neighbours remain. -/
theorem Bounds.left (h : Bounds R S) (sub : A ⊆ S) (xs : x ∈ S) (us : u ∈ S)
    (ux : R u x) (ua : u ∉ A) : (A.filter (R x)).card ≤ 2 := by
  have le : A.filter (R x) ⊂ S.filter (R x) :=
    (ssubset_iff_of_subset (filter_subset_filter _ sub)).mpr
      ⟨u, mem_filter.mpr ⟨us, h.sym ux⟩, fun hu => ua (mem_filter.mp hu).1⟩
  have := card_lt_card le
  have := h.deg x xs
  omega

def seen (R : V → V → Prop) [DecidableRel R] (A : Finset V) (c : V → Color) (x : V) :=
  (A.filter (R x)).image c

variable [DecidableEq V]

/-- A vertex whose neighbours are all nonzero can be moved to zero. -/
theorem Safe.move (p : Safe R A c) (h : Bounds R S) (out : 0 ∉ seen R A c x) :
    Safe R A (fun y => if y = x then 0 else c y) := by
  have nz {u : V} (hu : u ∈ A) (xu : R x u) : c u ≠ 0 :=
    fun eq => out (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, xu⟩, eq⟩)
  constructor
  · intro u hu v hv uv
    by_cases ux : u = x
    · subst u
      have vx : v ≠ x := fun eq => h.irr (eq ▸ uv)
      simpa [vx] using (nz hv uv).symm
    by_cases vx : v = x
    · subst v
      simpa [ux] using nz hu (h.sym uv)
    simpa [ux, vx] using p.edge _ hu _ hv uv
  · intro u hu v hv w hw uw vw ne eq
    by_cases ux : u = x
    · simp [ux] at ne
    by_cases vx : v = x
    · exact (ne (by simpa [vx] using eq)).elim
    exact p.pair _ hu _ hv _ hw uw vw (by simpa [ux] using ne) (by simpa [ux, vx] using eq)

end Four.Reduction

/-! Restoring a chain x,u,v,y whose two internal vertices were deleted. -/
namespace Four.Reduction
open Finset

def Fits (D : Finset Color) (a b p : Color) : Prop :=
  p ≠ a ∧ (p ≠ 0 → p ≠ b ∧ p ∉ D)

variable {D E : Finset Color} {a b : Color}

private theorem choose_two (le : D.card ≤ 2) (a b : Color) :
    ∃ i : Color, i ≠ a ∧ i ≠ b ∧ i ∉ D := by
  obtain ⟨i, hi⟩ := fresh (insert a (insert b D)) (by
    have := card_insert_le a (insert b D)
    have := card_insert_le b D
    omega)
  exact ⟨i, by simpa only [mem_insert, not_or] using hi⟩

/-- Either the two missing colours can be chosen immediately, or y
can be recoloured zero because all its old neighbours are nonzero. -/
theorem choose_inside (dx : D.card ≤ 2) (dy : E.card ≤ 2) (a b : Color) :
    (∃ p q, p ≠ q ∧ Fits D a b p ∧ Fits E b a q) ∨ (b ≠ 0 ∧ 0 ∉ E) := by
  by_cases az : a = 0
  · subst a
    by_cases bz : b = 0
    · subst b
      obtain ⟨p, pn, _, pd⟩ := choose_two dx 0 0
      obtain ⟨q, qn, qp, qe⟩ := choose_two dy 0 p
      exact .inl ⟨p, q, qp.symm, ⟨pn, fun _ => ⟨pn, pd⟩⟩, qn, fun _ => ⟨qn, qe⟩⟩
    · obtain ⟨p, pn, pb, pd⟩ := choose_two dx 0 b
      exact .inl ⟨p, 0, pn, ⟨pn, fun _ => ⟨pb, pd⟩⟩, Ne.symm bz, fun h => (h rfl).elim⟩
  · obtain ⟨q, qb, qa, qe⟩ := choose_two dy b a
    by_cases qz : q = 0
    · subst q
      exact .inr ⟨qb.symm, qe⟩
    · exact .inl ⟨0, q, Ne.symm qz, ⟨Ne.symm az, fun h => (h rfl).elim⟩,
        qb, fun _ => ⟨qa, qe⟩⟩

variable {V : Type} {R : V → V → Prop} [DecidableRel R] {S A : Finset V}
  {x y u v : V} {c g : V → Color}

/-- The two endpoints may coincide, as happens for a triangle. -/
structure Side (R : V → V → Prop) (S A : Finset V) (u v x : V) : Prop where
  sub : A ⊆ S
  mem : u ∈ S
  outside : u ∉ A
  other : v ∉ A
  tip : x ∈ A
  adj : R u x
  split : ∀ w ∈ S, w = u ∨ w = v ∨ w ∈ A
  only : ∀ w ∈ S, R u w → w = v ∨ w = x

theorem Side.bound (s : Side R S A u v x) (h : Bounds R S) (c : V → Color) :
    (seen R A c x).card ≤ 2 :=
  card_image_le.trans (h.left s.sub (s.sub s.tip) s.mem s.adj s.outside)

theorem Side.extra (s : Side R S A u v x) (r : Side R S A v u y) (h : Bounds R S)
    (keep : ∀ w ∈ A, g w = c w) (ne : g u ≠ g v)
    (fit : Fits (seen R A c x) (c x) (c y) (g u)) : Extra R S A g u := by
  have single (w : V) (wa : w ∈ A) (uw : R u w) : w = x :=
    (s.only _ (s.sub wa) uw).resolve_left (fun eq => s.other (eq ▸ wa))
  constructor
  · exact fun a ha b hb ua ub => (single a ha ua).trans (single b hb ub).symm
  · intro w ws uw
    rcases s.only w ws uw with eq | eq
    · rw [eq]
      exact ne
    · rw [eq, keep _ s.tip]
      exact fit.1
  · intro w ws z zs uz wz nz eq
    rcases s.split _ ws with wu | wv | wa
    · exact wu.symm
    · exact (ne (wv ▸ eq)).elim
    rw [keep _ wa] at eq
    rcases s.only _ zs uz with zv | zx
    · subst z
      have wy := (r.only _ ws (h.sym wz)).resolve_left (fun wu => s.outside (wu ▸ wa))
      exact ((fit.2 nz).1 (wy ▸ eq)).elim
    · subst z
      exact ((fit.2 nz).2 (mem_image.mpr
        ⟨w, mem_filter.mpr ⟨wa, h.sym wz⟩, eq.symm⟩)).elim

end Four.Reduction

/-! Extend induced-subgraph colourings across vertices of degree at most
one and across a pair of adjacent vertices of degree two. -/
namespace Four.Reduction
open Finset
variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R]
  {S A : Finset V} {x y u v : V} {c : V → Color}

theorem restore (h : Bounds R S) (s : Side R S A u v x) (r : Side R S A v u y)
    (uv : u ≠ v) (safe : Safe R A c) {p q : Color} (pq : p ≠ q)
    (fp : Fits (seen R A c x) (c x) (c y) p) (fq : Fits (seen R A c y) (c y) (c x) q) :
    ∃ g, Safe R S g := by
  let g (w : V) := if w = u then p else if w = v then q else c w
  have gu : g u = p := by simp [g]
  have gv : g v = q := by simp [g, uv.symm]
  have diff : g u ≠ g v := by rwa [gu, gv]
  have keep (w : V) (wa : w ∈ A) : g w = c w := by
    have wu : w ≠ u := fun eq => s.outside (eq ▸ wa)
    have wv : w ≠ v := fun eq => r.outside (eq ▸ wa)
    simp [g, wu, wv]
  refine ⟨g, safe.extend h.sym keep ?_⟩
  intro w ws out
  rcases s.split _ ws with wu | wv | wa
  · subst w
    exact s.extra r h keep diff (gu.symm ▸ fp)
  · subst w
    exact r.extra s h keep diff.symm (gv.symm ▸ fq)
  · exact (out wa).elim

theorem chain (h : Bounds R S) (s : Side R S A u v x) (r : Side R S A v u y)
    (uv : u ≠ v) (safe : Safe R A c) : ∃ g, Safe R S g := by
  rcases choose_inside (s.bound h c) (r.bound h c) (c x) (c y) with
    ⟨p, q, pq, fp, fq⟩ | ⟨_, out⟩
  · exact restore h s r uv safe pq fp fq
  · let d (w : V) := if w = y then 0 else c w
    have moved : Safe R A d := safe.move h out
    rcases choose_inside (s.bound h d) (r.bound h d) (d x) (d y) with
      ⟨p, q, pq, fp, fq⟩ | ⟨nz, _⟩
    · exact restore h s r uv moved pq fp fq
    · exact (nz (by simp [d])).elim

theorem leaf (h : Bounds R S) (le : (S.filter (R u)).card ≤ 1)
    (safe : Safe R (S.erase u) c) : ∃ g, Safe R S g := by
  have unique (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (ua : R u a)
      (ub : R u b) : a = b :=
    card_le_one.mp le _ (mem_filter.mpr ⟨ha, ua⟩) _ (mem_filter.mpr ⟨hb, ub⟩)
  have pick : ∃ d : Color, ∀ x ∈ S, R u x → d ≠ c x ∧ d ∉ seen R S c x := by
    by_cases ex : ∃ x ∈ S, R u x
    · obtain ⟨x, xs, ux⟩ := ex
      have bound : (seen R S c x).card ≤ 3 := card_image_le.trans (h.deg _ xs)
      obtain ⟨d, hd⟩ := fresh (insert (c x) (seen R S c x)) (by
        have := card_insert_le (c x) (seen R S c x)
        omega)
      refine ⟨d, ?_⟩
      intro y ys uy
      rw [unique y ys x xs uy ux]
      exact ⟨fun eq => hd (mem_insert.mpr (.inl eq)), fun hy => hd (mem_insert_of_mem hy)⟩
    · exact ⟨0, fun x xs ux => (ex ⟨x, xs, ux⟩).elim⟩
  obtain ⟨d, hd⟩ := pick
  let g (x : V) := if x = u then d else c x
  have gu : g u = d := by simp [g]
  have keep {x : V} (xu : x ≠ u) : g x = c x := by simp [g, xu]
  refine ⟨g, safe.extend h.sym (fun x hx => keep (mem_erase.mp hx).1) ?_⟩
  intro w ws out
  have eq : w = u := by
    by_contra wu
    exact out (mem_erase.mpr ⟨wu, ws⟩)
  subst w
  constructor
  · exact fun x hx y hy => unique x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  · intro x xs ux
    rw [gu, keep (show x ≠ u from fun eq => h.irr (eq ▸ ux))]
    exact (hd _ xs ux).1
  · intro x xs z zs uz xz _ eq
    by_contra ne
    rw [gu, keep (Ne.symm ne)] at eq
    exact (hd _ zs uz).2 (mem_image.mpr ⟨x, mem_filter.mpr ⟨xs, h.sym xz⟩, eq.symm⟩)

end Four.Reduction

/-! Apply the reduced theorem to the induced graph after all possible
vertex and two-vertex reductions. -/
namespace Four.Reduction
open Finset

def Reduced : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (H : Finset V), Core R H → ∃ f, Legal R (fun _ => True) f

variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R]
  {S : Finset V} {u v : V}

theorem induced (solve : Reduced) (h : Bounds R S)
    (minimum : ∀ x ∈ S, 2 ≤ (S.filter (R x)).card)
    (apart : ∀ x ∈ S, ∀ y ∈ S, R x y → (S.filter (R x)).card = 2 →
      (S.filter (R y)).card ≠ 2) : ∃ c, Safe R S c := by
  let rel (x y : S) := R x.val y.val
  let : DecidableRel rel := fun x y => inferInstanceAs (Decidable (R x.val y.val))
  let H : Finset S := univ.filter (fun x => (S.filter (R x.val)).card = 3)
  have high (x : S) : x ∈ H ↔ (S.filter (R x.val)).card = 3 := by simp [H]
  have adj (x y : S) : rel x y ↔ y.val ∈ S.filter (R x.val) :=
    ⟨fun xy => mem_filter.mpr ⟨y.property, xy⟩, fun hy => (mem_filter.mp hy).2⟩
  have core : Core rel H := by
    refine ⟨⟨fun xy => h.sym xy, h.irr, ?_⟩, ?_, ?_⟩
    · intro x hx a ha b hb c hc xa xb xc ab
      let N := (S.filter (R x.val)).filter (fun y => (S.filter (R y)).card = 3)
      have bound : N.card ≤ 2 := h.thin _ x.property ((high x).mp hx)
      have sub : ({a.val, b.val} : Finset V) ⊆ N :=
        insert_subset (mem_filter.mpr ⟨(adj _ _).mp xa, (high a).mp ha⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(adj _ _).mp xb, (high b).mp hb⟩))
      have ne : a.val ≠ b.val := fun eq => ab (Subtype.ext eq)
      have eq := eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact bound)
      have cn : c.val ∈ N := mem_filter.mpr ⟨(adj _ _).mp xc, (high c).mp hc⟩
      rw [← eq, mem_insert, mem_singleton] at cn
      exact cn.imp Subtype.ext Subtype.ext
    · intro x hx
      obtain ⟨a, b, c, ab, ac, bc, eq⟩ := card_eq_three.mp ((high x).mp hx)
      have an : a ∈ S := (mem_filter.mp
        (show a ∈ S.filter (R x.val) by simp [eq])).1
      have bn : b ∈ S := (mem_filter.mp
        (show b ∈ S.filter (R x.val) by simp [eq])).1
      have cn : c ∈ S := (mem_filter.mp
        (show c ∈ S.filter (R x.val) by simp [eq])).1
      refine ⟨⟨a, an⟩, ⟨b, bn⟩, ⟨c, cn⟩, fun e => ab (congrArg Subtype.val e),
        fun e => ac (congrArg Subtype.val e), fun e => bc (congrArg Subtype.val e), ?_⟩
      intro z
      simp only [adj, eq, mem_insert, mem_singleton, Subtype.ext_iff]
    · intro x hx
      have dx : (S.filter (R x.val)).card = 2 := by
        have lo := minimum _ x.property
        have hi := h.deg _ x.property
        have ne := mt (high x).mpr hx
        omega
      have all (y : S) (xy : rel x y) : y ∈ H := by
        apply (high y).mpr
        have lo := minimum _ y.property
        have hi := h.deg _ y.property
        have ne := apart _ x.property _ y.property xy dx
        omega
      obtain ⟨a, b, ab, eq⟩ := card_eq_two.mp dx
      have an := mem_filter.mp (show a ∈ S.filter (R x.val) by simp [eq])
      have bn := mem_filter.mp (show b ∈ S.filter (R x.val) by simp [eq])
      refine ⟨⟨a, an.1⟩, all _ an.2, ⟨b, bn.1⟩, all _ bn.2,
        fun e => ab (congrArg Subtype.val e), ?_⟩
      intro z
      simp only [adj, eq, mem_insert, mem_singleton, Subtype.ext_iff]
  obtain ⟨f, legal⟩ := solve S rel H core
  let g (x : V) := if hx : x ∈ S then f ⟨x, hx⟩ else 0
  have onS (x : V) (hx : x ∈ S) : g x = f ⟨x, hx⟩ := by simp [g, hx]
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy xy
    rw [onS _ hx, onS _ hy]
    exact legal.edge trivial trivial xy
  · intro x hx y hy z hz xz yz nz eq
    rw [onS _ hx] at nz eq
    rw [onS _ hy] at eq
    exact congrArg Subtype.val (legal.pair (z := ⟨z, hz⟩) trivial trivial xz yz nz eq)

theorem endpoint (h : Bounds R S) (us : u ∈ S) (vs : v ∈ S) (uv : R u v)
    (du : (S.filter (R u)).card = 2) : ∃ x, Side R S (S \ {u, v}) u v x := by
  have vn : v ∈ S.filter (R u) := mem_filter.mpr ⟨vs, uv⟩
  obtain ⟨x, xs⟩ := card_eq_one.mp
    (show ((S.filter (R u)).erase v).card = 1 by rw [card_erase_of_mem vn, du])
  obtain ⟨xv, xn⟩ := mem_erase.mp (show x ∈ (S.filter (R u)).erase v by simp [xs])
  obtain ⟨inS, ux⟩ := mem_filter.mp xn
  have xu : x ≠ u := fun eq => h.irr (eq ▸ ux)
  refine ⟨x, sdiff_subset, us, by simp, by simp,
    mem_sdiff.mpr ⟨inS, by simp [xv, xu]⟩, ux, ?_, ?_⟩
  · intro w ws
    by_cases wu : w = u
    · exact .inl wu
    by_cases wv : w = v
    · exact .inr (.inl wv)
    exact .inr (.inr (mem_sdiff.mpr ⟨ws, by simp [wu, wv]⟩))
  · intro w ws uw
    have wn : w ∈ S.filter (R u) := mem_filter.mpr ⟨ws, uw⟩
    rwa [← insert_erase vn, xs, mem_insert, mem_singleton] at wn

theorem all_subsets (solve : Reduced) (h : Bounds R S) : ∃ c, Safe R S c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases minimum : ∀ x ∈ S, 2 ≤ (S.filter (R x)).card
    · by_cases apart : ∀ x ∈ S, ∀ y ∈ S, R x y → (S.filter (R x)).card = 2 →
          (S.filter (R y)).card ≠ 2
      · exact induced solve h minimum apart
      · push Not at apart
        obtain ⟨u, us, v, vs, uv, du, dv⟩ := apart
        obtain ⟨x, sx⟩ := endpoint h us vs uv du
        obtain ⟨y, sy⟩ := endpoint h vs us (h.sym uv) dv
        rw [pair_comm v u] at sy
        have lt : S \ {u, v} ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
          ⟨u, us, by simp⟩
        obtain ⟨c, p⟩ := ih _ lt (h.sub lt.1)
        exact chain h sx sy (fun eq => h.irr (eq ▸ uv)) p
    · push Not at minimum
      obtain ⟨u, us, low⟩ := minimum
      obtain ⟨c, p⟩ := ih _ (erase_ssubset us) (h.sub (erase_subset _ _))
      exact leaf h (by omega) p

end Four.Reduction

/-! Reduction from the distance formulation to the core in which low
vertices have degree two and both their neighbours are high. -/

namespace Four
open Finset Reduction

theorem reduce (solve : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (H : Finset V),
    Core R H → ∃ f, Legal R (fun _ => True) f) :
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 3) →
    (∀ v : V, G.degree v = 3 →
      ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 2) →
    ∃ c : V → Fin 5, ∀ u v : V, u ≠ v → c u = c v →
      if c u = 0 then (1 : ℕ∞) < G.edist u v else (2 : ℕ∞) < G.edist u v := by
  intro V _ _ G _ sub sat
  have nb (x : V) : univ.filter (G.Adj x) = G.neighborFinset x := by
    ext y
    simp
  have bounds : Bounds G.Adj univ := by
    refine ⟨fun xy => xy.symm, G.irrefl, ?_, ?_⟩
    · intro x _
      rw [nb, G.card_neighborFinset_eq_degree]
      exact sub x
    · intro x _ dx
      rw [nb, G.card_neighborFinset_eq_degree] at dx
      simp only [nb, G.card_neighborFinset_eq_degree]
      exact sat _ dx
  obtain ⟨c, p⟩ := all_subsets solve bounds
  refine ⟨c, ?_⟩
  intro u v ne eq
  have no : ¬ G.Adj u v := fun uv => p.edge _ (mem_univ _) _ (mem_univ _) uv eq
  split
  · exact lt_of_not_ge fun le =>
      (SimpleGraph.edist_le_one_iff_adj_or_eq.mp le).elim no ne
  · next nz =>
      apply SimpleGraph.two_lt_edist_iff.mpr
      refine ⟨ne, no, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro w hw
      obtain ⟨uw, vw⟩ := G.mem_commonNeighbors.mp hw
      exact ne (p.pair _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) uw vw nz eq)

end Four
