module

public import Pairing.HeatSigns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Off-diagonal heat kernel and exponential moments uniform in the period -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ} {σ : ℝ}
local notation "Θ" => ∑ b, u b

def price (I : Type) [Fintype I] (T q : ℝ) := (2:ℝ)^Fintype.card I *
  Real.exp (T * (2*(Fintype.card I:ℝ)*q^2))

theorem price_pos (I : Type) [Fintype I] (T q : ℝ) : 0 < price I T q := by
  unfold price; positivity

variable {q : ℝ}

theorem wind_kernel (y : X) (hq : 0 ≤ q) (hu : ∀ b, 0 ≤ u b) :
    kernel δ u (0 : I → ℝ) y * Real.exp (q * mileage g y) ≤
      ∑ a : I → Bool, kernel δ u (wind q a) y := by
  unfold kernel
  rw [Finset.sum_mul,sum_comm (s := (univ : Finset (I → Bool)))]
  apply sum_le_sum
  intro s _
  by_cases h : dest δ s = y
  · subst y
    simpa using signs_le g hq hu s
  simp [h]

theorem off_diagonal (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hd : σ^2 ≤ Θ) (y : X) :
    kernel δ u (0 : I → ℝ) y * Real.exp (q * mileage g y) ≤
      price I Θ q * (8 / σ)^Fintype.card I := by
  refine (wind_kernel g y hq hu).trans ((sum_le_sum fun a _ =>
    envelope g (wind_le hq hq' a) hu hl hs hL hd y).trans_eq ?_)
  simp only [cost_wind,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,price,mul_assoc]

theorem mgf (hξ : ∀ i, |ξ i| ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) :
    ∑ s, run u ξ s ≤ Real.exp (Θ * cost ξ) := by
  let g₀ : Grid (axis (I := I) 1) 1 := ⟨AddEquiv.refl _, fun _ => rfl⟩
  have h := multiplier_prod g₀ 0 hξ hu hl
  rw [factors] at h
  have hr : 0 ≤ ∑ s, run u ξ s := sum_nonneg fun _ _ => run_nn hu _ _
  simpa only [mode,wave_zero',mul_one,← Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr,dispersion,Pi.zero_apply,AddChar.map_zero_eq_one,
    sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,
    sub_zero] using h

theorem moment (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) :
    ∑ s, run u (0 : I → ℝ) s * Real.exp (q * mileage g (dest δ s)) ≤ price I Θ q := by
  apply (sum_le_sum fun s _ => signs_le g hq hu s).trans
  rw [sum_comm]
  apply (sum_le_sum fun a _ => mgf (wind_le hq hq' a) hu hl).trans_eq
  simp only [cost_wind,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,price]

end AH.Census.Group.Heat
