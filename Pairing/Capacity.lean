module

public import Pairing.Layers
public import Pairing.Resistance
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pinned energy constants on two- and three-dimensional tori -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Spectral

variable (I : Type) [Fintype I] (n : ℕ) [NeZero n]

theorem torus_card : Fintype.card (Torus I n) = n ^ Fintype.card I := by
  simp [Torus]

def layer (r : ℕ) := ∑ k : Torus I n with width k = r, (dispersion k)⁻¹

theorem layer_pos [Nonempty I] {r : ℕ} (hr : 0 < r) :
    layer I n r ≤
      Fintype.card I * (2 * (4*(r:ℝ))^(Fintype.card I - 1)) * ((4 * (r:ℝ) / n)^2)⁻¹ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he (k : Torus I n) (hk : width k = r) :
      (dispersion k)⁻¹ ≤ ((4 * (r:ℝ) / n)^2)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by rw [← hk]; exact minimal k)
  unfold layer
  apply (sum_le_sum fun k hk => he k (mem_filter.mp hk).2).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast layer_count n I hr

theorem layer_sum : (∑ k : Torus I n, (dispersion k)⁻¹) =
    ∑ r ∈ Icc 1 n, layer I n r := by
  have he : ∀ k ∈ (univ : Finset (Torus I n)), width k ∈ range (n+1) :=
    fun k _ => mem_range.mpr (Nat.lt_succ_of_lt (width_lt k))
  rw [← sum_fiberwise_of_maps_to he,← show Icc 0 n = range (n+1) by ext; simp]
  have hz : layer I n 0 = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [width_zero (mem_filter.mp hk).2]
    simp [dispersion]
  have hi : Icc 0 n = insert 0 (Icc 1 n) := by ext; simp; omega
  rw [hi,sum_insert (by simp)]
  change layer I n 0 + _ = _
  rw [hz,zero_add]; rfl

theorem cap_two (h : Fintype.card I = 2) :
    resistance I n ≤ 4 * (1 + Real.log n) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he (r : ℕ) (hr : r ∈ Icc 1 n) : layer I n r ≤ (n:ℝ)^2 * (r:ℝ)⁻¹ := by
    have hr' : 0 < r := (mem_Icc.mp hr).1
    apply (layer_pos I n hr').trans_eq
    rw [h]
    norm_num
    field_simp
    ring
  have hs := sum_le_sum he
  rw [← Finset.mul_sum] at hs
  have hh := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  rw [resistance,layer_sum,torus_card,h,Nat.cast_pow,
    div_le_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))]

theorem cap_three (h : Fintype.card I = 3) :
    resistance I n ≤ 24 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he (r : ℕ) (hr : r ∈ Icc 1 n) : layer I n r ≤ 6 * (n:ℝ)^2 := by
    have hr' : 0 < r := (mem_Icc.mp hr).1
    apply (layer_pos I n hr').trans_eq
    rw [h]
    norm_num
    field_simp
    ring
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel] at hs
  rw [resistance,layer_sum,torus_card,h,Nat.cast_pow,
    div_le_iff₀ (by positivity)]
  linarith only [hs]

end AH.Spectral
