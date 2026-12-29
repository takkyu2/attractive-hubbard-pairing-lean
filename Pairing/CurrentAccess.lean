module

public import Pairing.CurrentRank
public import Pairing.PropagationJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A resolvent on boundary labels and a separate bound for the differentiated factor -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

open Patch
namespace Gauge
variable {X : Type} {r c : ι → X} {v w : κ → X} {g : Gauge X}
  {A D G K : SqR ι} {B b : Matrix ι κ ℝ} {C e : Matrix κ ι ℝ} {z : X}

variable {L : Matrix ι κ ℝ} {R : Matrix κ ι ℝ} {W : SqR κ}
  {H a f P : ℝ} {Q Q' J : SqR ι}

local notation "Y" => coat L W R a
local notation "V" => veil (left L) (right R) f

omit [DecidableEq κ] in
theorem kernel_estimate (hw : Profile W P) (hm : ∀ i j, W i j ≤ 1)
    (hx : Access W L R Q H) (ha : 0 ≤ a) (hf : a ≤ f)
    (hc : 2 * (a*H*P^2) ≤ 1)
    (hk : Controls (g.lift r c A) Y) (hh : Controls (g.lift c r G) Q)
    (hq : Controls Q' Q')
    (hd : ∀ z, g.Pays c (g.atCut z r c A D) V z)
    (hj : ∀ z, g.Pays r (g.atCut z c r G J) Q' z) :
    (1+A*G).det ≠ 0 ∧
    |observe (1+A*G) (D*G + A*J)| * g.save ≤
      tripleCost (f * tension (left L) (right R) (Q+Q')) := by
  have h₁ := lift_mul hk hh
  have h₂ := (hx.contract hw ha hc).1
  have h₃ := cap_coat hx.left hx.right hw.nn hm ha hf
  have h₄ : Controls Q (Q+Q') :=
    hx.major.mono fun i j => le_add_of_nonneg_right (hq.pos i j)
  refine ⟨isUnit_iff_ne_zero.mp (h₂.unit ((g.raw r r (A*G)).chain h₁)),
    rank_bound h₁ h₂ (h₃.mul h₄) ?_⟩
  intro z
  rw [Matrix.mul_add]
  exact cut_prod (((g.raw r c A).chain hk).chain h₃) hh (hd z) (hj z)

end Gauge
end AH.Wick.Flux
