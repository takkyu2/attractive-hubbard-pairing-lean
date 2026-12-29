module

public import Pairing.StrongTravel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Volume and bin-pair prices in the full physical excursion estimate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Veil

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}
local notation "x₀" => (m:ℝ)
local notation "d₁" => Fintype.card I
local notation "u₇" => Real.exp (-x₀)

namespace Buffer
variable (h : Buffer m w)
local notation "p₀" => Real.exp (-(200*x₀))
local notation "e₀" => Real.exp x₀
include h

theorem small_volume (hd : d₁ ≤ 3) (hb : b*x₀^j ≤ e₀)
    (ha : a ≤ b*x₀^j*w^d₁) : a ≤ Real.exp (19*x₀) := by
  have hw := h.pos
  refine ha.trans ((mul_le_mul hb
    ((pow_le_pow_right₀ h.one hd).trans (pow_le_pow_left₀ hw.le h.top 3))
    (by positivity) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_ofNat]
  congr 1
  ring

theorem bill (hd : d₁ ≤ 3) (ht₀ : 0 ≤ H) (ht : H ≤ 8*w^2)
    (ha : 0 ≤ a) (hv : a ≤ Real.exp (19*x₀)) :
    a^2*p₀*(debit I H)^2*16 ≤ u₇ := by
  have he := pow_le_pow_left₀ (debit_nn I ht₀) (h.debit_le hd ht) 2
  have hf : 16 ≤ e₀ := by linarith only [Real.add_one_le_exp x₀,h.size]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha hv 2) (Real.exp_pos _).le) he (sq_nonneg _) (by positivity))
    hf (by norm_num) (by positivity)).trans ?_
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [h.size]

end Buffer

end AH.Census.Group.Heat.Motion
