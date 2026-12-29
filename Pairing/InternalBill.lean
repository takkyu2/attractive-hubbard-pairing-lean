module

public import Pairing.PanelCurrent
public import Pairing.Veil
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Total variation of the internal physical gates, including the primary moves -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.ArrayCore
open GibbsTrace

variable {n : ℕ} {X σ : Type} {D : SqR (Grid n X)} {r : ℝ}

theorem primary_volume {s : Placed n X} (h : Piece.regular r (s.tile D))
    (hv : (s.tile D).volume ≤ 1) :
    Patch.volume (s.primary D) ≤ if (s.tile D).charged then 1 else 0 := by
  cases s with
  | quiet a p =>
    change Patch.volume (0 : SqR a.Idx) ≤ 0
    simp [Patch.volume]
  | move a b =>
    let H := D.submatrix a.pos b.pos
    have hn : ∀ i j, 0 ≤ H i j := h.1
    change Patch.volume (directed H) ≤ 1
    refine le_trans ?_ (show overlap H ≤ 1 from hv)
    simp [Patch.volume,directed,Fintype.sum_sum_type,overlap,abs_of_nonneg (hn _ _)]

variable [Fintype σ] [LinearOrder σ] {A : σ → Placed n X}

theorem primary_bound (hr : ∀ s, Piece.regular r (pieces D A s))
    (hv : ∀ s, (pieces D A s).volume ≤ 1) :
    Patch.volume (primary D A) ≤ ((univ.filter (fun s => (pieces D A s).charged)).card:ℝ) := by
  rw [Patch.volume,Fintype.sum_sigma]
  have he : ∑ s, Patch.volume (mainAt D A s) ≤
      ((univ.filter (fun s => (pieces D A s).charged)).card:ℝ) := by
    apply (sum_le_sum (s := univ) fun s _ => primary_volume (s := A s) (hr s) (hv s)).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact le_rfl
  refine le_trans ?_ he
  refine sum_le_sum fun s _ => sum_le_sum fun u _ => ?_
  rw [Fintype.sum_sigma,sum_eq_single s]
  · simp [primary]
  · intro t _ ht
    simp [primary,blockDiagonal'_apply_ne _ _ _ (Ne.symm ht)]
  simp

theorem volume_sum (hr : ∀ s, Piece.regular r (pieces D A s))
    (hv : ∀ s, (pieces D A s).volume ≤ 1) :
    Patch.volume (pulled D A D) ≤
      Flux.cost (remainder D A) + ((univ.filter (fun s => (pieces D A s).charged)).card:ℝ) := by
  have he : Flux.cost (remainder D A) = Patch.volume (remainder D A) := sum_comm
  rw [he]
  refine le_trans ?_ (add_le_add le_rfl (primary_bound hr hv))
  rw [Patch.volume,Patch.volume,Patch.volume,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hh := abs_add_le (remainder D A i j) (primary D A i j)
  rwa [remainder,Matrix.sub_apply,sub_add_cancel] at hh

end AH.Wick.Clock.ArrayCore
