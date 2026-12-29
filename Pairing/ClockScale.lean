module

public import Pairing.ExchangeClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Cost per inspected disjoint pair in exchange units -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census

variable {J : Type} [Fintype J] {n m : ℕ} (s : Fin m ↪ Coord n)

def dimension (J : Type) [Fintype J] := (Fintype.card (Fock J):ℝ)

theorem state_size (J : Type) [Fintype J] :
    dimension J = 4 ^ Fintype.card J := by
  simp only [dimension,Fock,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
  push_cast
  rw [← mul_pow]
  norm_num

theorem size_real (J : Type) [Fintype J] :
    dimension (J × Bool) = 16 ^ Fintype.card J := by
  rw [state_size,Fintype.card_prod,Fintype.card_bool,mul_comm,pow_mul]
  norm_num

def perPair (d L : ℝ) := 4096 * Real.exp (2*(4+32768*d^3) * L)

theorem tax_identity (y : ℝ) (j : ℕ) :
    16^j * (y^j * (4*16^j)^2) = 16 * (4096*y)^j := by
  have he : (4096:ℝ)^j = ((16:ℝ)^j)^3 := by
    rw [← pow_mul,mul_comm j,pow_mul]
    norm_num
  rw [mul_pow (4096:ℝ),he]
  ring

theorem tax_bound (J : Type) [Fintype J] {S : Finset (Coord n)} {d τ L : ℝ}
    (hc : (border S).card ≤ 2) (hd : 0 ≤ d) (hl : duration S τ ≤ L) :
    tax S (J × Bool) 1 τ d ≤ 16 * perPair d L ^ Fintype.card J := by
  have hb : 1 ≤ (4:ℝ) * dimension (J × Bool) := by
    rw [size_real]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have he : clockCost 1 (duration S τ) d (Fintype.card (J × Bool)) ≤
      Real.exp (2*(4+32768*d^3)*L) ^ (Fintype.card J) := by
    rw [clockCost,← Real.exp_nat_mul,Real.exp_le_exp,Fintype.card_prod,Fintype.card_bool]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_left hl (by positivity))
    exact le_of_eq (by ring)
  change dimension (J × Bool) * (clockCost 1 (duration S τ) d (Fintype.card (J × Bool)) *
    (4*dimension (J × Bool))^(border S).card) ≤ _
  have hd' : 0 < dimension (J × Bool) := by rw [size_real]; positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul he (pow_le_pow_right₀ hb hc) (by positivity) (by positivity)) (by positivity))
  rw [size_real,perPair,tax_identity]

variable {t U β η D : ℝ}

theorem count_rate (ht : 0 < t) (hU : 0 < U) (β : ℝ) :
    dt (side n)*(β*U/2)*m = duration (bin s) (β*scale t U)/(4*(t/U)^2) := by
  rw [duration,bin,card_image_of_injective _ s.injective,card_univ,Fintype.card_fin,scale]
  field_simp
  ring

theorem small_rate (ht : 0 < t) (hU : 0 < U) (hη : 0 < η)
    (hD : 0 < D) (h : D ≤ duration (bin s) (β*scale t U)) :
    192/(dt (side n)*(β*U/2)*m*η^2) ≤ (32*(t/U)/(Real.sqrt D*η))^2 := by
  rw [count_rate s ht hU,div_pow _ (Real.sqrt D*η),mul_pow (Real.sqrt _),Real.sq_sqrt hD.le]
  have hl := hD.trans_le h
  field_simp
  linarith

end AH.Census
