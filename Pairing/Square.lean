module

public import Pairing.Star
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Completing the square in the electron representation

The decrease from virtual single occupancy is paid for by the square of
the star of hopping bonds. Expanding it gives the pair Dirichlet form,
nearest-neighbour pair repulsion, and an explicit small error per electron.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
variable {A : Op X} {t U ν β : ℝ}

theorem complete_square (ha : A.IsSymm) (β t : ℝ) (hU : 0 < U) (x : X) :
    -(scale t U/4) * ev A β (fan δ x * fan δ x) ≤
      U/2 * ev A β (mismatch x) - t * ev A β (mismatch x * fan δ x) := by
  have h := ev_square ha β (mismatch x - (t/U) • fan δ x)
  rw [transpose_sub,transpose_smul,mismatch_t,fan_t, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    mismatch_sq,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,ev_sub,ev_sub,
    ev_sub,ev_smul,ev_smul,ev_smul,ev_smul,← ev_t ha β (fan δ x * mismatch x),transpose_mul,
    mismatch_t,fan_t] at h
  unfold scale
  field_simp at h ⊢
  linarith only [h]

theorem diagonal_sum (ha : A.IsSymm) (β : ℝ) (hs : Simple δ) :
    (∑ x, ∑ j, ev A β (spokes δ x j * spokes δ x j)) + 4 * ev A β (pairK δ) ≤
      8 * Fintype.card I * ev A β (N X) := by
  have e := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun j _ =>
    link_energy ha β (hs.distinct δ x j).symm
  have en : (∑ x, ∑ j, ev A β (siteN (near δ x j))) =
      (∑ x : X, ∑ _ : Dir I, ev A β (siteN x)) :=
    sum_near_rev δ (fun x _ => ev A β (siteN x))
  have ek := congrArg (ev A β) (pairK_twice δ)
  simp only [ev_sum,ev_add] at ek
  have evn : ∑ x, ev A β (siteN x) = ev A β (N X) := (ev_sum A β univ siteN).symm
  simp only [sum_add_distrib,← Finset.mul_sum] at e
  rw [en] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,dir_card,Nat.cast_mul,
    Nat.cast_ofNat,evn,ek] at e
  unfold spokes
  linarith only [e]

theorem eliminate (ha : A.IsSymm) (β t : ℝ) (hU : 0 < U) (hs : Simple δ) :
    -(scale t U/4) * (∑ x, ev A β (fan δ x * fan δ x)) ≤
      U/2 * ev A β (defects X) - t * ev A β (kinetic δ) := by
  have e := sum_le_sum (s := univ) fun x _ => complete_square δ ha β t hU x
  rwa [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    kinetic_odd δ ha β hs,← ev_sum A β univ mismatch] at e

theorem H_decomposition (t U ν : ℝ) :
    H δ t U (chem (Fintype.card I) t U ν) = (U/2) • defects X - t • kinetic δ +
      ((4 * Fintype.card I - ν) * scale t U / 2) • N X := by
  rw [H,defects_eq,chem]
  module

local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "Lop" => H δ t U m
variable (hs : Simple δ) (h : Cold (Fintype.card I) t U ν β)
include hs h

theorem fan_sum :
    (∑ x, ev Lop β (fan δ x * fan δ x)) + 4 * ev Lop β (pairK δ) ≤
      (8 * d + loss d t U) * ev Lop β (N X) := by
  have hv : 0 < (Fintype.card X : ℝ) := by positivity
  have hn : (Fintype.card X:ℝ) * (loss d t U * density δ t U m β) = loss d t U * ev Lop β (N X) := by
    rw [density,avg_ev]; field_simp
  have e := sum_le_sum (s := univ) fun x _ => fan_square_bound δ hs h x
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hn] at e
  linarith only [e,diagonal_sum δ (H_symm δ t U m) β hs]

theorem electronic_lower :
    scale t U * (ev Lop β (pairK δ) - (ν/2 + loss d t U/4) * ev Lop β (N X)) ≤
      ev Lop β Lop := by
  have e : ev Lop β Lop = U/2 * ev Lop β (defects X) - t * ev Lop β (kinetic δ) +
      ((4 * d - ν) * scale t U / 2) * ev Lop β (N X) := by
    conv_lhs => arg 3; rw [H_decomposition]
    rw [ev_add,ev_sub,ev_smul,ev_smul,ev_smul]
  rw [e]
  linarith only [eliminate δ (H_symm δ t U m) β t h.hU hs,
    mul_le_mul_of_nonneg_left (fan_sum δ hs h) h.Jpos.le]

end AH
