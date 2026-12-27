import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.ByContra

namespace Four
variable {V : Type}

structure Thin (D : V → V → Prop) (H : Finset V) : Prop where
  symm : ∀ {x y}, D x y → D y x
  irr : ∀ {x}, ¬D x x
  two : ∀ x ∈ H, ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H,
    D x a → D x b → D x c → a ≠ b → c = a ∨ c = b

def Internal (D : V → V → Prop) (H : Finset V) (x : V) : Prop :=
  ∃ y ∈ H, ∃ z ∈ H, y ≠ z ∧ D x y ∧ D x z

def Closed (D : V → V → Prop) (H A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ H, D x y → y ∈ A

def Around {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)

def Circle (D : V → V → Prop) (A : Finset V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → V, Function.Injective v ∧
    (∀ x, x ∈ A ↔ ∃ i, v i = x) ∧ (∀ i j, D (v i) (v j) ↔ Around i j)

structure Marked (D L : V → V → Prop) (S M : Finset V) : Prop where
  sub : M ⊆ S
  internal : ∀ x ∈ M, Internal D S x
  indep : ∀ x ∈ M, ∀ y ∈ M, ¬D x y
  thin : ∀ x ∈ S, x ∉ M → ∀ y ∈ S, y ∉ M → ∀ z ∈ S, z ∉ M →
    D x y → D x z → y = z
  paired : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → ∀ z ∈ S, D x z → D y z →
    (∃ u ∈ M, L x u) ∨ (∃ u ∈ M, L y u)

structure Layout (D L : V → V → Prop) (H S M : Finset V)
    (P : Finset (Finset V)) : Prop where
  sub : S ⊆ H
  closed : Closed D H S
  marks : Marked D L S M
  cover : ∀ x ∈ H, x ∉ S → ∃ A ∈ P, x ∈ A
  inside : ∀ A ∈ P, A ⊆ H
  apart : ∀ A ∈ P, Disjoint A S
  sep : (↑P : Set (Finset V)).PairwiseDisjoint id
  stable : ∀ A ∈ P, Closed D H A
  cycle : ∀ A ∈ P, Circle D A
  link : ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ H, y ∉ S → L x y → D x y

end Four

/-! The reduced graph and partial packing colourings. -/
namespace Four
variable {V : Type}

abbrev Color := Fin 5

def Link (R : V → V → Prop) (H : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ v, v ∉ H ∧ R x v ∧ R y v

structure Core (R : V → V → Prop) (H : Finset V) : Prop extends Thin R H where
  high : ∀ x ∈ H, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ z, R x z ↔ z = a ∨ z = b ∨ z = c
  low : ∀ x, x ∉ H → ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ ∀ z, R x z ↔ z = a ∨ z = b

def Region (R : V → V → Prop) (H S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ (x ∉ H ∧ ∀ y, R x y → y ∈ S)

structure Legal (R : V → V → Prop) (U : V → Prop) (f : V → Color) : Prop where
  edge : ∀ ⦃x y⦄, U x → U y → R x y → f x ≠ f y
  pair : ∀ ⦃x y z⦄, U x → U y → R x z → R y z → f x ≠ 0 → f x = f y → x = y

structure Painted (R : V → V → Prop) (H S : Finset V) (f : V → Color) : Prop where
  legal : Legal R (Region R H S) f
  live : ∀ x ∈ S, ∀ y ∈ H, y ∉ S → Link R H x y → f x ≠ 0

end Four

/-! A four-clique in the auxiliary graph. A side may be direct (0),
subdivided by a degree-two vertex (1), or subdivided by a marked vertex
coloured 0 (2) or 4 (3). -/
namespace Four
variable {V : Type}

structure Board (K : Finset V) (t : V → V → Fin 4) : Prop where
  size : K.card = 4
  sym : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t x y = t y x
  low : ∀ x ∈ K, ∃ y ∈ K, x ≠ y ∧ t x y = 1
  direct : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → x ≠ z → t x y = 0 → t x z = 0 → y = z
  special : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → x ≠ z → t x y = 3 → t x z = 3 → y = z

structure Patch (K : Finset V) (t : V → V → Fin 4) (ban b : V → V → Color) (c : V → Color) : Prop where
  diff : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → c x ≠ 0 → c x ≠ c y
  edge : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → c x ≠ b x y
  pair : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → x ≠ z → b x y ≠ 0 → b x y = b x z → y = z
  direct : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t x y = 0 → b x y = c y
  sym : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t x y ≠ 0 → b x y = b y x
  stay : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t x y = 3 → b x y = 4
  move : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → t x y = 2 →
    c x ≠ 4 ∧ b x y ≠ 4 ∧ (b x y ≠ 0 → b x y ≠ ban x y)
  distinct : ∀ x ∈ K, ∀ y ∈ K, ∀ u ∈ K, ∀ v ∈ K, x ≠ y → u ≠ v →
    t x y = 2 → t u v = 2 → b x y ≠ 0 → b x y = b u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)

end Four

namespace Four
variable {V : Type}
def Near (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ (R x y ∨ ∃ z, R x z ∧ R y z)

structure Phase (R : V → V → Prop) (H S M : Finset V) : Prop where
  core : Core R H
  sub : S ⊆ H
  cl : Closed R H S
  mark : Marked R (Link R H) S M

def Twin (R : V → V → Prop) (H M : Finset V) (v : V) :=
  ∃ w ∈ M, Link R H v w

/-- Pending vertices belong to four-cliques. Only pairs of pending vertices
may still conflict. A marked neighbour of such a vertex keeps its old colour. -/
structure Partial (R : V → V → Prop) (H S M B : Finset V) (f : V → Color) : Prop where
  edge : ∀ ⦃x y⦄, Region R H S x → Region R H S y → R x y → f x = f y → x ∈ B ∧ y ∈ B
  pair : ∀ ⦃x y z⦄, Region R H S x → Region R H S y → R x z → R y z →
    f x ≠ 0 → f x = f y → x ≠ y → x ∈ B ∧ y ∈ B
  live : ∀ x ∈ S, ∀ y ∈ H, y ∉ S → Link R H x y → f x ≠ 0
  keep : ∀ x ∈ B, ∀ v ∈ M, R x v →
    (Twin R H M v → f v = 0 ∧ ∀ z, z ∉ H → R v z → f z = 4) ∧
    (¬ Twin R H M v → f v = 4 ∧ ∀ z, z ∉ H → R v z → f z = 0)

end Four
