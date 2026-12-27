import Target
import Reduction
import FirstRegion
import Cliques
import FourCliques
import CycleStep

/-!
El Zein and Mortada, Conjecture 4 (arXiv:2603.25113v1, p. 27).

After the low-degree reductions, mark vertices in the subgraph of
degree-three vertices. Brooks' theorem colours the auxiliary graph
outside its four-cliques. Each such clique is treated locally on
the actual graph. A list-colouring argument then extends the
colouring to every remaining cycle and its incident low vertices.
-/

open Four

theorem wishpool_solution : wishpool_target_prop := by
  apply Four.reduce
  intro V _ _ R _ H core
  apply all_regions core
  · intro S M phase
    apply initial phase
    intro K B f block sub small part
    obtain ⟨W⟩ := block.wire phase
    obtain ⟨b,c,patch⟩ := tile W.board (W.ban f) (W.ban_sym f)
    obtain ⟨g,fit⟩ := W.fit patch
    have change : W.Change B f g b c := ⟨sub,small,part,fit,patch⟩
    exact ⟨g,change.repaired⟩
  · exact fun {_ _ _} => Four.extend core
