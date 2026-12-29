module

public import Pairing.PropagationInverse
public import Pairing.CurrentBlocks

/-! # The product and inverse rules with a marked derivative on one factor -/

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

theorem cut_inv (ha : A.det ≠ 0) (hd : g.Pays c (g.atCut z r c A D) K z)
    (hg : Controls (g.lift c r A⁻¹) G) :
    g.Pays r (g.atCut z c r A⁻¹ (rateInv A D)) (G*K*G) z := by
  rw [atCut,rateInv,shift_inv ha]
  exact ((hd.before ((g.raw c r A⁻¹).chain hg)).after hg).neg

theorem cut_part (s : σ → X) (r c : ι → σ) (M D : SqR σ) (g : Gauge X) (z : X) :
    g.atCut z (s ∘ r) (s ∘ c) (M.submatrix r c) (D.submatrix r c) =
      (g.atCut z s s M D).submatrix r c := by
  ext i j
  rw [atCut,Matrix.submatrix_apply,atCut,shift_apply,shift_apply]
  rfl

theorem cut_prod {L T F U : SqR ι}
    (ha : Controls A G) (ht : Controls (g.lift c r L) T)
    (hd : g.Pays c (g.atCut z r c A D) F z)
    (hu : g.Pays r (g.atCut z c r L U) K z) :
    g.Pays r (g.atCut z r r (A*L) (D*L+A*U)) (F*T+G*K) z := by
  rw [atCut,shift_mul A D L U _ (g.q z ∘ c)]
  exact (hd.after ht).add (hu.before ha)

theorem cut_load {S T : Matrix κ ι ℝ} {H U : Matrix ι κ ℝ}
    (ha : A.det ≠ 0) (hi : Controls (g.lift c r A⁻¹) G) (hc : Controls C S)
    (hb : Controls (g.lift r w B) H)
    (hd : g.Pays c (g.atCut z r c A D) K z)
    (he : g.Pays c (g.atCut z v c C e) T z)
    (hf : g.Pays w (g.atCut z r w B b) U z) :
    g.Pays w (g.atCut z v w (load A B C) (rateLoad A B C D b e))
      ((T * G + S * (G*K*G))*H + S*G*U) z := by
  rw [atCut,load,rateLoad,shift_mul (C*A⁻¹) _ B b _ (g.q z ∘ r),
    shift_mul C e _ _ _ (g.q z ∘ c)]
  exact (((he.after hi).add ((cut_inv ha hd hi).before hc)).after hb).add
    (hf.before (hc.mul ((g.raw c r A⁻¹).chain hi)))

end Gauge
end AH.Wick.Flux
