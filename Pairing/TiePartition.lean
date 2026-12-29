module

public import Pairing.TieLayer
public import Pairing.BlockFamily
import Mathlib.Tactic.Ring

/-! # Exact normalization of the augmented packets before imposing divergence -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

def expanded (t : E → ℤ) (x : E → Off) :=
  ∑ T, ∑ J, K.branch G t J T x

theorem sum_slices (t : E → ℤ) :
    ∑ T, sliceMass G t T = ∏ e, coeff (G.n e) (t e) := by
  refine (Tensor.expand (fun e => G.defect e (t e)) (fun e => G.openMass e (t e))).trans ?_
  exact prod_congr rfl fun e _ => rest_add ..

theorem sum_corrections (ht : t ∈ base G.n) (T : Finset E) :
    HasSum (fun x => ∑ J, K.branch G t J T x) (sliceMass G t T) := by
  have h := family univ (fun J => K.branch G t J T)
    (fun J => sliceMass G t T * (K.system G t).layer J (K.remnant G t) T)
    (fun J _ => K.branch_mass G ht J T)
  rw [← mul_sum] at h
  have he := (K.system G t).identity univ T
  rw [powerset_univ] at he
  rw [show (∑ J, (K.system G t).layer J (K.remnant G t) T) = 1 from he,mul_one] at h
  exact h

theorem partition (ht : t ∈ base G.n) :
    HasSum (K.expanded G t) (∏ e, coeff (G.n e) (t e)) := by
  rw [← sum_slices G t]
  exact family univ (fun T x => ∑ J, K.branch G t J T x)
    (sliceMass G t) (fun T _ => K.sum_corrections G ht T)

end Kit
end AH.Tie
