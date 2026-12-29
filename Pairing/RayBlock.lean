module

public import Pairing.RayBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Aligned independent blocks in each time interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

structure Block (w i b s t : ℕ) : Prop where
  scale : i ≤ w
  place : b ≤ w
  start : s ≤ b * 16^i
  stop : (b+1) * 16^i ≤ t
  comparable : t-s < 32 * 16^i

theorem align (hs : s < t) (ht : t ≤ w) : ∃ i b, Block w i b s t := by
  by_cases h : t-s = 1
  · exact ⟨0,s,by constructor <;> omega⟩
  let i := Nat.log 16 ((t-s)/2)
  have h₁ : 16^i ≤ (t-s)/2 := Nat.pow_log_le_self _ (by omega)
  have h₂ : (t-s)/2 < 16^i*16 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₃ : i ≤ (t-s)/2 := Nat.log_le_self ..
  have hp : 0 < 16^i := by positivity
  let b := s / 16^i + 1
  have ha := Nat.mod_add_div s (16^i)
  rw [mul_comm (16^i)] at ha
  have hb := Nat.mod_lt s hp
  have hc := Nat.div_le_self s (16^i)
  refine ⟨i,b,by omega,by unfold b; omega,?_,?_,by omega⟩
  · unfold b; rw [Nat.add_mul,one_mul]; omega
  unfold b; rw [Nat.add_mul,Nat.add_mul,one_mul]; omega

def kernel (w j : ℕ) : ℝ :=
  ∑ i ∈ range (w+1), if j < 32*16^i then 1/(64:ℝ)^i else 0

theorem share (hi : i ≤ w) (hj : j < 32*16^i) : 1/(64:ℝ)^i ≤ kernel w j := by
  have hb : ∀ u ∈ range (w+1), 0 ≤ (if j < 32*16^u then 1/(64:ℝ)^u else 0) :=
    fun u _ => by split <;> positivity
  have hh := single_le_sum hb (mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [ite_eq_left hj] at hh
  exact hh

theorem kernel_total (w m : ℕ) : ∑ j ∈ range m, kernel w j ≤ 64 := by
  unfold kernel
  rw [sum_comm]
  have he (i) (_ : i ∈ range (w+1)) :
      (∑ j ∈ range m, if j < 32*16^i then 1/(64:ℝ)^i else 0) ≤ (1/2:ℝ)^i*32 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hc : ((range m).filter (fun j => j < 32*16^i)).card ≤ 32*16^i :=
      (card_le_card (t := range (32*16^i)) (fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq
        (card_range _)
    have hc' : (((range m).filter (fun j => j < 32*16^i)).card:ℝ) ≤ 32*16^i :=
      by exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_one,mul_div_assoc,← div_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) i) (by norm_num)
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul]
  linarith [half_sum (w+1)]

end AH.Cubic.RayPath
