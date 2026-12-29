module

public import Pairing.PackedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The clock size with three strings of fields at fixed physical times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]

variable {θ : ℝ}


def short (θ : ℝ) (n : ℕ) := ⌊θ*n⌋₊
def long (k m : ℕ) (θ : ℝ) (n : ℕ) := n - (2*k+m+2*short θ n)
def spanCount (k m a b : ℕ) := (a+k) + ((b+m)+(b+k))

theorem short_le (h : θ ∈ Set.Icc (0:ℝ) (1/4)) (n : ℕ) : 4*short θ n ≤ n := by
  have he := Nat.floor_le (mul_nonneg h.1 (Nat.cast_nonneg (α := ℝ) n))
  unfold short
  have hh : 4 * (⌊θ*n⌋₊:ℝ) ≤ n := by
    linarith only [he,mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hh

theorem split_time (k m : ℕ) (h : θ ∈ Set.Icc (0:ℝ) (1/4))
    (hn : 4*k + 2*m ≤ n) :
    spanCount k m (long k m θ n) (short θ n) = n := by
  have hh := short_le h n
  unfold long spanCount
  omega

theorem short_limit (h : θ ∈ Set.Icc (0:ℝ) (1/4)) :
    Tendsto (fun n => (short θ n:ℝ)*dt n) atTop (𝓝 θ) := by
  have hl : Tendsto (fun n => θ - dt n) atTop (𝓝 θ) := by
    simpa using Wire.dt_zero.const_sub θ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [dt,← div_eq_mul_inv,le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
    unfold short
    linarith only [Nat.lt_floor_add_one (θ*n)]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [dt,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (mul_nonneg h.1 (Nat.cast_nonneg _))

theorem long_limit (k m : ℕ) (h : θ ∈ Set.Icc (0:ℝ) (1/4)) :
    Tendsto (fun n => (long k m θ n:ℝ)*dt n) atTop (𝓝 (1-2*θ)) := by
  have hl : Tendsto (fun n => (1:ℝ)-((2*k+m)*dt n+2*((short θ n:ℝ)*dt n)))
      atTop (𝓝 (1-2*θ)) := by
    simpa using ((Wire.dt_zero.const_mul (2*(k:ℝ)+m)).add
      ((short_limit h).const_mul 2)).const_sub 1
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (4*k+2*m),eventually_gt_atTop 0] with n hn hn'
  have hh : (long k m θ n:ℝ)+k+((short θ n+m)+(short θ n+k:ℝ)) = n := by
    exact_mod_cast (show long k m θ n+k+((short θ n+m)+(short θ n+k)) = n from split_time k m h hn)
  have he : (n:ℝ)*dt n = 1 := mul_inv_cancel₀ (by positivity)
  linarith only [congrArg (fun z : ℝ => z*dt n) hh,he]

end AH.Sweep
