module

public import Pairing.EdgeTransport
public import Pairing.LocalSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The fast residual is quadratically small between even tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  {w : Arc X I → ℝ} {a : X → ℝ} {A B T : Op X} {β ρ r s : ℝ}
  (hd : Fintype.card I ≤ 3) (hw : Admissible w a)
  (h : Rare T β ρ) (ha : Bound A r) (hr : 0 ≤ r) (hb : Bound B s) (hs : 0 ≤ s)
include hd hw h ha hr hb hs

theorem rough_R (S : Finset X) :
    |ev T β (B * remainder δ w S A)| ≤ 384*S.card*ρ*s*r := by
  have hc : ((touching δ S).card:ℝ) ≤ 6*S.card := by exact_mod_cast touch_size δ hd S
  have hρ := h.nn
  exact (test_sum (w := edgeWeight w) (fun e => hw.hop (e,false))
    (fun e _ => rough_rest h ha hr hb hs e.1 (tail δ e))
    (by positivity) hc (by norm_num)).trans_eq (by ring)

variable (hq : Preserves B)
include hq

theorem fine_R (S : Finset X) :
    |ev T β (B * remainder δ w S A)| ≤ 192*S.card*ρ^2*s*r := by
  have hc : ((touching δ S).card:ℝ) ≤ 6*S.card := by exact_mod_cast touch_size δ hd S
  exact (test_sum (w := edgeWeight w) (fun e => hw.hop (e,false))
    (fun e _ => fine_rest h ha hr hb hs hq e.1 (tail δ e))
    (by positivity) hc (by norm_num)).trans_eq (by ring)

variable {S : Finset X} (hδ : Simple δ) (hp : Preserves A) (hl : Away S A)
include hδ hp

omit [Fintype I] hd hw in
theorem test_edge (e g : X × I) :
    |ev T β (B * (ad (link g.1 (tail δ g)) (aux e.1 (tail δ e) A) -
      if g = e then (2:ℝ) • ad (credit e.1 (tail δ e)) A else 0))| ≤ 512*ρ*s*r := by
  split
  · subst g
    have hρ := h.nn
    exact (near_credit h hp ha hr hb hs hq (ends δ hδ e)).trans
      (by linarith only [show 0 ≤ ρ*s*r by positivity])
  rename_i hne
  rw [sub_zero]
  exact far_credit h hp ha hr hb hs hq δ hδ (Ne.symm hne)

include hl

theorem test_step {e : X × I} (he : e ∈ touching δ S) :
    |ev T β (B * (ad (walk δ w) (aux e.1 (tail δ e) A) -
      (2*edgeWeight w e) • ad (credit e.1 (tail δ e)) A))| ≤
        79872*S.card*ρ*s*r := by
  let F (g : X × I) := ad (link g.1 (tail δ g)) (aux e.1 (tail δ e) A) -
    if g = e then (2:ℝ) • ad (credit e.1 (tail δ e)) A else 0
  have hc : ((touching δ (collar δ S)).card:ℝ) ≤ 78*S.card := by
    have hh := (touch_size δ hd (collar δ S)).trans
      (Nat.mul_le_mul_left 6 (collar_size δ hd S))
    rw [← Nat.mul_assoc] at hh
    exact_mod_cast hh
  have hf (g : X × I) : |ev T β (B * F g)| ≤ 512*ρ*s*r :=
    test_edge δ h ha hr hb hs hq hδ hp e g
  have hρ := h.nn
  have hv := test_sum (w := edgeWeight w) (fun g => hw.hop (g,false)) (fun g _ => hf g)
    (by positivity) hc (by norm_num)
  have he' := touch_sub δ S he
  rw [local_walk δ hw.rev_eq ((aux_away hl).mono (collar_inc δ he))]
  simp only [F,smul_sub,smul_ite,smul_zero,smul_smul,sum_sub_distrib,
    sum_ite_eq',he',ite_true] at hv
  rw [mul_comm (2:ℝ)]
  exact hv.trans_eq (by ring)

end AH.Effective
