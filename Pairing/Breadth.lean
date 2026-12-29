module

public import Pairing.Packing
public import Pairing.BeaconCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cost of all marked discs meeting a prescribed finite set -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon

variable {Ω : Type} [Fintype Ω] {d : Ω → Ω → ℕ} {b : ℝ}

def hits (d : Ω → Ω → ℕ) (T : Finset Ω) (p : Ω × Ω) :=
  ∃ z ∈ T, d z p.1 ≤ 9*(span d p+1)

def breadth (d : Ω → Ω → ℕ) (T : Finset Ω) (p : Ω × Ω) :=
  if hits d T p then span d p+1 else 0

theorem breadth_price (hb : 1024 ≤ b) (k l : ℕ) (hl : l ≤ 9*(k+1)) :
    toll b k * (b^(k+1)-1) ≤ (1/b^5) * ((1/2:ℝ)^l * (1/2:ℝ)^k) := by
  have h₁ : 1 ≤ b := by linarith
  have hp := zero_lt_one.trans_le h₁
  have h₂ : (2:ℝ)^(l+k) ≤ b^(k+1) := by
    rw [show (1024 : ℝ) = 2^10 by norm_num] at hb
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show l+k ≤ 10*(k+1) by omega)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hb _)
  have ht : 0 ≤ toll b k := by unfold toll; positivity
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) ht).trans
  rw [toll,← pow_add,div_pow,one_pow]
  have hh : b^(k+1) * b^5 * 2^(l+k) ≤ b^(7+14*k) := by
    apply (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ b^(k+1) * b^5)).trans
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega)
  field_simp
  linarith only [hh]

theorem breadth_sum (hb : 1024 ≤ b) (hg : ∀ v, ∑ z, (1/2:ℝ)^d v z ≤ 256) (T : Finset Ω) :
    (∑ p : Ω × Ω, toll b (span d p) * (b^(breadth d T p)-1)) ≤
      (T.card:ℝ) * (65536/b^5) := by
  have hb' : 0 < b := by linarith
  let f (p : Ω × Ω) (z : Ω) := 1/b^5 * ((1/2:ℝ)^d z p.1 * (1/2:ℝ)^span d p)
  have hf (p z) : 0 ≤ f p z := by unfold f; positivity
  trans ∑ p : Ω × Ω, ∑ z ∈ T, f p z
  · apply sum_le_sum
    intro p _
    rw [breadth]
    split
    · rename_i h
      obtain ⟨z,hz,h⟩ := h
      exact (breadth_price hb _ _ h).trans (single_le_sum (fun z _ => hf p z) hz)
    rw [pow_zero,sub_self,mul_zero]
    exact sum_nonneg fun _ _ => hf p _
  rw [sum_comm]
  have he : (T.card:ℝ) * (65536/b^5) = ∑ _z ∈ T, 65536/b^5 := by
    rw [sum_const,nsmul_eq_mul]
  rw [he]
  apply sum_le_sum
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [f,span,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun u _ => mul_le_mul_of_nonneg_left (hg u)
      (by positivity : 0 ≤ (1/2:ℝ)^d z u))) (by positivity : 0 ≤ 1/b^5)).trans
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg z)
    (by norm_num : (0:ℝ) ≤ 256)) (by positivity : 0 ≤ 1/b^5)).trans_eq (by ring)

end AH.Sweep.Beacon
