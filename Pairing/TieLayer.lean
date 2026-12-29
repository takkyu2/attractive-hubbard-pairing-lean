module

public import Pairing.TieGroup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weight of a specified set of defects and a specified set of corrections -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Kit

variable [Fintype I] {J : Finset I}

def remnant (t : E → ℤ) (F : Finset E) := (K.system G t).residual univ F

def sliceMass (t : E → ℤ) (T : Finset E) :=
  (∏ e ∈ T, G.defect e (t e)) * ∏ e ∈ Tᶜ, G.openMass e (t e)

def branch (t : E → ℤ) (J : Finset I) (T : Finset E) (x : E → Off) :=
  if K.legal J T then
    den G.baseline x * (K.insideWeight G t J T x * ∏ e ∈ Tᶜ, G.plain e (t e) (x e)) *
      ((∏ e ∈ T, G.defect e (t e)) * K.remnant G t (K.frozen J T))
  else 0

theorem remnant_congr (h : ∀ e ∈ F, t e = y e) :
    K.remnant G t F = K.remnant G y F := by
  refine (K.system G t).local_residual (Q := K.system G y) rfl rfl rfl ?_
  intro i _ hi
  have he : K.sample G t i = K.sample G y i := by
    funext x
    rw [sample,sample]
    split
    · exact prod_congr rfl fun e he => by rw [h e (hi (K.inside i he))]
    rfl
  exact congrArg (mean G.baseline) he

theorem branch_mass (ht : t ∈ base G.n) (J : Finset I) (T : Finset E) :
    HasSum (K.branch G t J T) (sliceMass G t T *
      (K.system G t).layer J (K.remnant G t) T) := by
  unfold branch
  by_cases hj : K.legal J T
  · have hq := Pays.cells G.law (Tᶜ) (fun e => G.plain e (t e))
      (fun e => G.openMass e (t e)) (fun e _ => G.plain_pays e _)
    have hp := (Pays.join G.law (K.in_sum G ht hj) hq (K.in_reads G hj)
      (Reads.cells _ (fun e => G.plain e (t e))) disjoint_compl_right).total
    have he := hp.mul_right ((∏ e ∈ T, G.defect e (t e)) * K.remnant G t (K.frozen J T))
    rw [Cluster.System.layer,ite_eq_left (show (K.system G t).mix J ∧
      (K.system G t).present J T from hj)]
    simp only [ite_eq_left hj]
    convert he using 1
    unfold sliceMass frozen region
    rw [show (K.system G t).used = K.used from rfl]
    ring
  have hn : ¬ ((K.system G t).mix J ∧ (K.system G t).present J T) := hj
  simp only [ite_eq_right hj,Cluster.System.layer,ite_eq_right hn,mul_zero]
  exact hasSum_zero

end Kit
end AH.Tie
