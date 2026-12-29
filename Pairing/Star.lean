module

public import Pairing.LinkEnergy
public import Pairing.Geometry
public import Pairing.Sharp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Bond stars

The sum of all hops incident on x is odd at x. In its square, terms
from two different bonds are odd at their non-shared endpoints.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)

def spokes (x : X) (j : Dir I) := link x (near δ x j)
def fan (x : X) := ∑ j : Dir I, spokes δ x j
def pairK : Op X := ∑ x, ∑ i, pairEnergy x (x+δ i)
def defects (X : Type) [Fintype X] := ∑ x : X, mismatch x

theorem defects_eq (X : Type) [Fintype X] : defects X = N X - (double X + double X) := by
  simp only [defects,N,double,site_decomposition,num_eq,sum_add_distrib,add_sub_cancel_right]

theorem fan_t (x : X) : (fan δ x)ᵀ = fan δ x := by
  simp only [fan,spokes,transpose_sum,link_t]

theorem fan_odd (hs : Simple δ) (x : X) : OddAt x (fan δ x) := by
  rw [OddAt,fan,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun j _ => odd_link (hs.distinct δ x j).symm

theorem fan_total : ∑ x, fan δ x = kinetic δ + kinetic δ := by
  rw [show ∑ x, fan δ x = ∑ a, link (dst δ a) (src δ a) from sum_near δ link]
  have h (s : Bool) :
      ∑ a, hop s (src δ a) (dst δ a) = ∑ a, hop s (dst δ a) (src δ a) := by
    conv_rhs => rw [← sum_rev]
    simp only [src_rev,dst_rev]
  simp only [link,jump,kinetic,sum_add_distrib,h]
  abel

theorem pairK_twice :
    ∑ x, ∑ j : Dir I, pairEnergy x (near δ x j) = pairK δ + pairK δ :=
  sum_near_twice δ pairEnergy energy_symm

theorem kinetic_odd {A : Op X} (ha : A.IsSymm) (β : ℝ) (hs : Simple δ) :
    ∑ x, ev A β (mismatch x * fan δ x) = ev A β (kinetic δ) := by
  have e (x : X) : 2 * ev A β (mismatch x * fan δ x) = ev A β (fan δ x) := by
    have h := congrArg (ev A β) (fan_odd δ hs x)
    rw [ev_add, ← ev_t ha β (fan δ x * mismatch x),transpose_mul,mismatch_t,fan_t,← two_mul] at h
    exact h
  have he := sum_congr (s₁ := univ) rfl (fun x _ => e x)
  rw [← Finset.mul_sum,← ev_sum A β univ (fan δ),fan_total,ev_add] at he
  linarith only [he]

theorem rms_link (t U μ β : ℝ) (x y : X) :
    rms (H δ t U μ) β (link x y) ≤ 4 * Real.sqrt (density δ t U μ β) := by
  have ha := H_symm δ t U μ
  rw [link,jump,jump]
  apply (rms_add ha β _ _).trans
  apply (add_le_add (rms_add ha β _ _) (rms_add ha β _ _)).trans
  exact (add_le_add (add_le_add (rms_hop ..) (rms_hop ..))
    (add_le_add (rms_hop ..) (rms_hop ..))).trans_eq (by ring)

def crossBound (d : ℕ) (t U n : ℝ) := 32 * hopConst d * (t/U) * n
def loss (d : ℕ) (t U : ℝ) := (2*(d:ℝ))^2 * (32 * hopConst d * (t/U))

variable {t U ν β : ℝ} (hs : Simple δ) (h : Cold (Fintype.card I) t U ν β)
local notation "d" => Fintype.card I
local notation "m" => chem d t U ν
local notation "ρ" => density δ t U m β
local notation "A" => H δ t U m
include hs h

theorem spoke_cross (x : X) {j k : Dir I} (e : j ≠ k) :
    |ev A β (spokes δ x j * spokes δ x k)| ≤ crossBound d t U ρ := by
  have ha := H_symm δ t U m
  have h₁ : OddAt (near δ x j) (spokes δ x j) := by
    rw [spokes,link_symm]
    exact odd_link (hs.distinct δ x j)
  have h₂ : Commute (mismatch (near δ x j)) (spokes δ x k) :=
    even_link (hs.distinct δ x j).symm ((hs.unique δ x).ne e.symm)
  have he (i l : Dir I) : rms A β (spokes δ x i * spokes δ x l) ≤ 4 * (4 * Real.sqrt ρ) :=
    (rms_mul ha β (link_bound ..) (by norm_num) _).trans
      (mul_le_mul_of_nonneg_left (rms_link ..) (by norm_num))
  apply ((h₁.mul_right h₂).estimate ha β).trans
  have ht := h.ht
  have hU := h.hU
  have hn := density_pos δ t U m β
  have hc := hopConst_pos d
  have et (l : Dir I) : (spokes δ x l)ᵀ = spokes δ x l := link_t ..
  rw [transpose_mul,et,et]
  refine (mul_le_mul (odd_density δ hs.nz h (near δ x j)) (add_le_add (he j k) (he k j))
    (add_nonneg (rms_nonneg ..) (rms_nonneg ..)) (by positivity)).trans_eq ?_
  unfold crossBound
  linear_combination 32 * hopConst d * (t/U) * (Real.sq_sqrt hn.le)

theorem fan_square_bound (x : X) :
    ev A β (fan δ x * fan δ x) ≤
    (∑ j, ev A β (spokes δ x j * spokes δ x j)) + loss d t U * ρ := by
  have hn := density_pos δ t U m β
  have ht := h.ht
  have hU := h.hU
  have hc := hopConst_pos d
  have hw : 0 ≤ crossBound d t U ρ := by unfold crossBound; positivity
  have e (j k : Dir I) : ev A β (spokes δ x j * spokes δ x k) ≤
      (if k = j then ev A β (spokes δ x j * spokes δ x j) else 0) + crossBound d t U ρ := by
    by_cases eq : k = j
    · subst k
      simp [hw]
    rw [ite_eq_right eq,zero_add]
    exact (le_abs_self _).trans (spoke_cross δ hs h x (Ne.symm eq))
  rw [fan,Finset.sum_mul,ev_sum]
  simp only [Finset.mul_sum,ev_sum]
  apply (sum_le_sum fun j _ => sum_le_sum fun k _ => e j k).trans
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,dir_card,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,loss,crossBound]
  exact le_of_eq (by ring)

end AH
