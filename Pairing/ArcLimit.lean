module

public import Pairing.EulerWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Variable numbers of Euler factors, including zero-length arcs -/

@[expose] public section
noncomputable section
open Classical Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Wire
open GibbsTrace

variable {k : ℕ → ℕ} {s : ℝ}
section General
variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
  [NormedAlgebra ℚ A] [CompleteSpace A]

theorem partial_limit {f : ℝ → A} {x : A} (hf : HasDerivAt f x 0) (h : f 0 = 1)
    (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n) (hs : Tendsto (fun n => (k n:ℝ)*dt n) atTop (𝓝 s)) :
    Tendsto (fun n => f (dt n)^k n) atTop (𝓝 (exp (s • x))) := by
  let g (r : ℝ) := exp (r • x)
  have hg : HasDerivAt g x 0 := by simpa [g] using hasDerivAt_exp_smul_const x (0:ℝ)
  have h₀ : g 0 = 1 := by simp [g]
  let c := ‖x‖ + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have he : Tendsto (fun n : ℕ => (n:ℝ) * ‖f (dt n)-g (dt n)‖ * Real.exp c) atTop (𝓝 0) := by
    have ht := ((first_order hf h).sub (first_order hg h₀)).norm.mul_const (Real.exp c)
    simpa only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
      (Nat.cast_nonneg _),sub_self,norm_zero,zero_mul] using ht
  have ht : Tendsto (fun n => g (dt n)^k n) atTop (𝓝 (exp (s • x))) := by
    apply (hs.smul_const x).exp.congr
    intro n
    rw [show g (dt n) = exp (dt n • x) from rfl,← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  apply ht.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hk,step_norm hf h,step_norm hg h₀] with n hn hp hq
  rw [dist_comm,dist_eq_norm]
  have hr : 1 ≤ 1 + c / (n:ℝ) := le_add_of_nonneg_right (by positivity)
  have hs' := (pow_le_pow_right₀ hr hn).trans (Real.one_add_div_pow_le_exp
    (show -(n:ℝ) ≤ c from (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hc))
  exact (pow_distance hr hp hq (k n)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (norm_nonneg _)) hs' (by positivity) (by positivity))
end General

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem partial_thermal (A : SqR ι) (β : ℝ) (hk : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hs : Tendsto (fun n => (k n:ℝ)*dt n) atTop (𝓝 s)) :
    Tendsto (fun n => (stepM A (dt n*β))^(k n)) atTop (𝓝 (thermal A (s*β))) := by
  have he : HasDerivAt (fun x : ℝ => 1 + x • ((-β) • A)) ((-β) • A) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const ((-β) • A)).const_add 1
  simpa only [stepM,thermal,smul_smul,mul_neg,neg_smul,smul_neg] using!
    partial_limit he (by simp) hk hs

def early (s : ℝ) (n : ℕ) := ⌊s*((n:ℝ)-2)⌋₊
def late (s : ℝ) (n : ℕ) := n - 2 - early s n

variable (hs : s ∈ Set.Icc (0:ℝ) 1)
include hs
theorem early_split {n : ℕ} (hn : 2 ≤ n) : n = early s n + 1 + (late s n + 1) := by
  have h : early s n ≤ n-2 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have he := (Nat.floor_le (mul_nonneg hs.1 (sub_nonneg.mpr h2))).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr h2) hs.2)
    have hu : (early s n:ℝ) ≤ (↑(n-2):ℝ) := by
      rw [Nat.cast_sub hn,Nat.cast_ofNat]; exact he
    exact Nat.cast_le.mp hu
  unfold late
  omega

theorem early_limit : Tendsto (fun n => (early s n:ℝ)*dt n) atTop (𝓝 s) := by
  have h : Tendsto (fun n => s - 3*dt n) atTop (𝓝 s) := by
    simpa using (dt_zero.const_mul 3).const_sub s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [dt,← div_eq_mul_inv (early s n:ℝ),le_div_iff₀ hn',sub_mul,mul_assoc,inv_mul_cancel₀ hn'.ne',mul_one]
    unfold early
    linarith only [hs.2,Nat.lt_floor_add_one (s*((n:ℝ)-2))]
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Nat.floor_le (mul_nonneg hs.1 (sub_nonneg.mpr hn'))
  rw [dt,← div_eq_mul_inv,div_le_iff₀ (by linarith : (0:ℝ)<n)]
  unfold early
  linarith only [h1,hs.1]

theorem late_limit : Tendsto (fun n => (late s n:ℝ)*dt n) atTop (𝓝 (1-s)) := by
  have h : Tendsto (fun n => 1 - 2 * dt n - (early s n:ℝ)*dt n) atTop (𝓝 (1-s)) := by
    simpa using ((dt_zero.const_mul 2).const_sub 1).sub (early_limit hs)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have he : (n:ℝ) = early s n + 1 + ((late s n:ℝ) + 1) := by exact_mod_cast early_split hs hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : (n:ℝ) * dt n = 1 := mul_inv_cancel₀ hn'.ne'
  linarith only [congrArg (fun a : ℝ => a * dt n) he,hm]

end AH.Wire
