import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 3) →
    (∀ v : V, G.degree v = 3 →
      ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 2) →
    ∃ c : V → Fin 5, ∀ u v : V, u ≠ v → c u = c v →
      if c u = 0 then (1 : ℕ∞) < G.edist u v else (2 : ℕ∞) < G.edist u v
