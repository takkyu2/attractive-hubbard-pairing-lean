module

public import Pairing.BondCredit
public import Pairing.BondCollar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Identification of the diagonal and control of the off-diagonal bond terms -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X I : Type} [Fintype X] {x y : X} {A B T : Op X} {β ρ r s : ℝ}
variable (h : Rare T β ρ) (hp : Preserves A) (ha : Bound A r) (hr : 0 ≤ r)
  (hb : Bound B s) (hs : 0 ≤ s)
include h ha hr hb hs

theorem rough_rest (x y : X) :
    |ev T β (B * rest x y A)| ≤ 32*ρ*s*r := by
  have he := bnd_ad (link_bound x y) ha (by norm_num) hr
  have e (z w : X) := h.test_right w hb hs ((mismatch_bound z).mul he (by norm_num)
    (by positivity)) (by positivity)
  rw [rest,Matrix.mul_add,ev_add]
  exact ((abs_add_le ..).trans (add_le_add (e x y) (e y x))).trans_eq (by ring)

variable (hq : Preserves B)
include hq

theorem fine_rest (x y : X) :
    |ev T β (B * rest x y A)| ≤ 16*ρ^2*s*r := by
  have he := bnd_ad (link_bound x y) ha (by norm_num) hr
  have e (z w : X) := h.test_two z w hq hb hs he (by positivity)
  rw [rest,Matrix.mul_add,ev_add]
  exact ((abs_add_le ..).trans (add_le_add (e x y) (e y x))).trans_eq (by ring)

include hp
theorem near_credit (hxy : x ≠ y) :
    |ev T β (B * (ad (link x y) (aux x y A) - (2:ℝ) • ad (credit x y) A))|
        ≤ 416*ρ*s*r := by
  have he := bnd_ad (link_bound x y) ha (by norm_num) hr
  have e := h.test_right x hb hs ((link_bound x y).mul he (by norm_num) (by positivity))
    (by positivity)
  have k := h.test_left x hq hb hs (he.mul (link_bound x y) (by positivity) (by norm_num))
    (by positivity)
  have hh := extra_ad h hxy hp hb hs ha hr
  have dg := aux_diagonal hxy hp
  have eq : ad (link x y) (aux x y A) - (2:ℝ) • ad (credit x y) A =
      ad (extra x y) A + (ad (link x y) (aux x y A) - ad (link x y * link x y) A) := by
    rw [extra,ad_sub,ad_smul]
    abel
  rw [eq,dg,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_add,ev_add,ev_smul,ev_add]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (add_le_add hh (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add e k))
    (by norm_num))).trans_eq (by ring)

variable [AddCommGroup X] (δ : I → X) (hδ : Simple δ)
include hδ

theorem far_credit {e g : X × I} (he : e ≠ g) :
    |ev T β (B * ad (link g.1 (tail δ g)) (aux e.1 (tail δ e) A))| ≤ 512*ρ*s*r := by
  have h₁ := bnd_ad (link_bound g.1 (tail δ g)) (aux_bound ha hr e.1 (tail δ e))
    (by norm_num) (by positivity)
  have h₂ := hb.mul h₁ hs (by positivity)
  have k {z : X} (ho : OddAt z (link e.1 (tail δ e))) (hz : z ≠ g.1 ∧ z ≠ tail δ g) :
      OddAt z (B * ad (link g.1 (tail δ g)) (aux e.1 (tail δ e) A)) := by
    have hu := aux_odd ho hp
    have hv := even_link hz.1.symm hz.2.symm
    exact ((hu.mul_left hv).sub (hu.mul_right hv)).mul_left (hq z)
  rcases free_end δ hδ he with hx|hy
  · exact (h.odd (k (odd_link (ends δ hδ e)) hx) h₂ (by positivity)).trans_eq (by ring)
  exact (h.odd (k (odd_both (ends δ hδ e)) hy) h₂ (by positivity)).trans_eq (by ring)

end AH.Effective
