module

public import Pairing.TickProbe
public import Pairing.ClockShift

/-! # A freely chosen interior cut without changing the physical pair numerator -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records Wire

variable {X : Type} [Fintype X] {n m : ℕ}

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)
  (x y : X) (v : Fin (side n))
local notation "o" => tick (width X I) v

theorem at_interior (T : Record X (side n)) :
    (spacetime δ t U μ β i T).adjugate (o,x) (o,y) =
      value (prepend (jump x y) (rows δ t U μ β i (T ∘ toLast v))) := by
  rw [staged_signal,ordered,rotate_field,signal_eq,word,chain_val]
  rfl

omit [AddCommGroup X] in
theorem same_mass (T : Record X (side n)) :
    mass U β (T ∘ toLast v) = mass U β T :=
  Equiv.prod_comp (toLast v) (fun j => rates (β*U/2) (β*U/2 * Fintype.card X) (dt (side n)) (T j))

theorem at_interior_total :
    (∑ T : Record X (side n), mass U β T *
      (spacetime δ t U μ β i T).adjugate (o,x) (o,y) ^ 2) =
      marked δ t U μ β i x y (side n) := by
  refine Fintype.sum_equiv ((toLast v).symm.arrowCongr (Equiv.refl (Mark X))) _ _ fun T => ?_
  change _ = mass U β (T ∘ toLast v) *
    value (prepend (jump x y) (rows δ t U μ β i (T ∘ toLast v))) ^ 2
  rw [at_interior,same_mass]

theorem at_interior_lower {C : ℝ}
    (h : ∃ᶠ N in atTop, ∃ n, N = side n ∧ ∃ v : Fin (side n),
      C * (∑ T : Record X N, mass U β T * (spacetime δ t U μ β i T).det ^ 2) ≤
        ∑ T : Record X (side n), mass U β T * (spacetime δ t U μ β i T).adjugate
          (tick (width X I) v,x) (tick (width X I) v,y) ^ 2) :
    C ≤ G δ t U μ β x y := by
  by_contra! hc
  obtain ⟨N,⟨n,rfl,w,hw⟩,hz,ht⟩ := (h.and_eventually
    (((partition_limit δ t U μ β i).eventually (lt_mem_nhds (Z_pos ..))).and
    ((correlation_limit δ t U μ β i x y).eventually (gt_mem_nhds hc)))).exists
  rw [at_interior_total] at hw
  simp only [grid_value] at hw
  exact ht.not_ge ((le_div_iff₀ hz).mpr hw)

end AH.Sweep
