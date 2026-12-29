module

public import Pairing.TollJoined
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact subtraction of all old contacts from the one-particle log price -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Tolls
variable (D : Tolls I Y X) {f : I → X} {a b : Pick Y} {x y : X}
local notation "ℓ" => line r w
variable [Fintype I] [Fintype Y]
local notation "G₀" => D.graph

theorem addition (hd : D.short) (hw : singly w) (hi : i ∉ S)
    (hf : Background.inside G₀ D.W ℓ f (insert i S)) :
    Roll.change (Socket.price D.W G₀ ℓ f) i S =
      Real.log (D.W i (ℓ i) (f i)) - ∑ j ∈ S, D.cost i j (f i) (f j) := by
  rw [Socket.price_step _ _ hi,D.joined_sum hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  have hai : i ∈ insert i S := mem_insert_self ..
  have ha (j : I) (hj : j ∈ S) := assigned r hw (i := i) (j := j)
    (fun h => hi (h.symm ▸ hj))
  refine Eq.trans ?_ (sum_subset (filter_subset (fun j => D.range i j ≤ D.reach) S) (fun j hj he => ?_))
  · refine sum_congr rfl fun j hj => ?_
    have hm := (mem_filter.mp hj).1
    have haj : j ∈ insert i S := mem_insert_of_mem hm
    have hc := D.pair_on hd hw hf hai haj (fun h => hi (h.symm ▸ hm))
    rw [fee,ite_eq_left ⟨ha j hm,hf.1 i hai,hf.1 j haj⟩,ite_eq_left hc,Real.log_exp]
  have hn : D.reach < D.range i j := lt_of_not_ge fun hz => he (mem_filter.mpr ⟨hj,hz⟩)
  rw [(hd i j hn _ _ (ha j hj) _ _ (hf.1 i hai) (hf.1 j (mem_insert_of_mem hj))).2,neg_zero]

end Tolls
end AH.Fibre.Lane
