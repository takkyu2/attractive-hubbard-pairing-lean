module

public import Pairing.TestResidual
public import Pairing.LocalGenerator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Summation of the second-order error on a finite collar -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation Wire

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  {w : Arc X I → ℝ} {a : X → ℝ} {A B T : Op X} {β ρ r s l : ℝ} {S : Finset X}
  (hd : Fintype.card I ≤ 3) (hw : Admissible w a)
  (ha : Bound A r) (hr : 0 ≤ r) (hl : Away S A)
local notation "W" => boost δ w S A
include hd hw ha hr hl

theorem test_boost (hδ : Simple δ) (h : Rare T β ρ) (hp : Preserves A)
    (hb : Bound B s) (hs : 0 ≤ s) (hq : Preserves B) :
    |ev T β (B * (ad (walk δ w) W - (2:ℝ) • ad (rebated δ w) A))| ≤
      958464*S.card^2*ρ*s*r := by
  have hc : ((touching δ S).card:ℝ) ≤ 6*S.card := by exact_mod_cast touch_size δ hd S
  have hf (e : X × I) (he : e ∈ touching δ S) := test_step δ hd hw h ha hr hb hs hq hδ hp hl he
  have hρ := h.nn
  have hd' := test_sum (w := edgeWeight w) (fun g => hw.hop (g,false))
    hf (by positivity) hc (by norm_num)
  rw [boost,ad_sum_right,rebated_local δ w hl,Finset.smul_sum,← sum_sub_distrib]
  simp only [ad_smul_right,smul_sub,smul_smul] at hd' ⊢
  convert hd' using 1
  · simp only [mul_left_comm (edgeWeight w _) (2:ℝ),sq]
  ring

def slow (w : Arc X I → ℝ) (a : X → ℝ) (S : Finset X) (l : ℝ) (A : Op X) :=
  ad (field a) A + l • ad (field a) (boost δ w S A) - (1/2:ℝ) • ad (walk δ w) (boost δ w S A)

theorem field_boost :
    Bound (ad (field a) W) (199680*(S.card:ℝ)^2*r) := by
  have he := field_bound hw (boost_bound δ hd hw ha hr S)
    (by positivity) (boost_away δ w hl)
  have hc : ((collar δ S).card:ℝ) ≤ 13*S.card := by exact_mod_cast collar_size δ hd S
  exact he.mono (by linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (S.card:ℝ)*r)])

theorem slow_bound (hn : 0 ≤ l) (hu : l ≤ 1) :
    Bound (slow δ w a S l A) (500000*(1+S.card:ℝ)^2*r) := by
  have he := walk_bound δ hd hw (boost_bound δ hd hw ha hr S)
    (by positivity) (boost_away δ w hl)
  have hc : ((collar δ S).card:ℝ) ≤ 13*S.card := by exact_mod_cast collar_size δ hd S
  apply (((field_bound hw ha hr hl).add ((field_boost δ hd hw ha hr hl).smul hn)).sub
    (he.smul (by norm_num : (0:ℝ) ≤ 1/2))).mono
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (S.card:ℝ)*r),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (S.card:ℝ)^2*r),
    show 0 ≤ (S.card:ℝ)*r by positivity,hr,show 0 ≤ (S.card:ℝ)^2*r by positivity]

theorem test_slow (hδ : Simple δ) (h : Rare T β ρ) (hp : Preserves A)
    (hb : Bound B s) (hs : 0 ≤ s) (hq : Preserves B) (hn : 0 ≤ l) :
    |ev T β (B * (slow δ w a S l A - ad (effective δ w a) A))| ≤
      (199680*l+479232*ρ)*(S.card:ℝ)^2*s*r := by
  have eq : slow δ w a S l A - ad (effective δ w a) A =
      l • ad (field a) W - (1/2:ℝ) • (ad (walk δ w) W - (2:ℝ) • ad (rebated δ w) A) := by
    rw [slow,effective,ad_sub,field_eq hp]
    module
  have hf := ev_abs h.sym (hb.mul (field_boost δ hd hw ha hr hl) hs (by positivity)) β
  rw [eq,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,ev_sub,ev_smul,ev_smul]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf hn) (mul_le_mul_of_nonneg_left
    (test_boost δ hd hw ha hr hl hδ h hp hb hs hq) (by norm_num))).trans_eq (by ring)

end AH.Effective
