module

public import Pairing.MotionProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exponential off-diagonal decay measured from the nearest rounded point on the mean line -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem moving_kernel (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (ht : σ^2 ≤ Θ) (y : X) (v : I → ℤ) :
    massAt δ (drift p) u y * Real.exp (q*((mileage g (y - project g v):ℝ) - deviationCost p Θ v)) ≤
      price I Θ q * (16/σ)^Fintype.card I := by
  have hh : q ≤ 1 := by linarith only [hq']
  apply (boost_distance g hp hq hh hu y v).trans
  have he (a : I → Bool) : massAt δ (boost (drift p) (AH.offset (wind q a))) u y ≤
      (16/σ)^Fintype.card I := by
    have hξ (i : I) : |wind q a i| ≤ 1/2 := by unfold wind; split <;> simp only [abs_neg,abs_of_nonneg hq,hq']
    have hr := boost_rate (drift_half hp) (offset_bound hξ)
    rw [show 16/σ = 8/(σ/2) by ring]
    exact upper g hr (by norm_num) hu (fun b => by linarith only [hl b]) (half_pos hs)
      ((half_le_self hs.le).trans hL) (by linarith only [ht]) y
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => he a) (Real.exp_pos _).le).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,price]
  ring

def rounded (p : I → ℝ) (T : ℝ) (i : I) : ℤ := ⌊2*T*p i⌋

theorem rounding (p : I → ℝ) (T : ℝ) : deviationCost p T (rounded p T) ≤ d₀ := by
  have h (i : I) : |(rounded p T i:ℝ)-2*T*p i| ≤ 1 := by
    unfold rounded
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (2*T*p i)]
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem round_kernel (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 1 ≤ σ) (hL : σ ≤ L)
    (ht : σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2) (y : X) :
    massAt δ (drift p) u y ≤ (32/σ)^Fintype.card I *
      Real.exp (3*d₀ - (mileage g (y-project g (rounded p Θ)):ℝ)/(2*σ)) := by
  have hs' := zero_lt_one.trans_le hs
  have hq : 1/(2*σ) ≤ 1/2 := by field_simp; linarith only [hs]
  apply le_of_mul_le_mul_right _
    (Real.exp_pos (1/(2*σ) * ((mileage g (y-project g (rounded p Θ)):ℝ) -
      deviationCost p Θ (rounded p Θ))))
  apply (moving_kernel g hp (by positivity) hq hu hl hs' hL ht y (rounded p Θ)).trans
  rw [price,mul_right_comm,← mul_pow,show 2*(16/σ) = 32/σ by ring,
    mul_assoc ((32/σ)^Fintype.card I),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (rounding p Θ) (by positivity : 0 ≤ σ)
  field_simp
  linarith only [h₁,mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) (Fintype.card I)),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ σ*d₀ by positivity),show 0 ≤ σ*d₀ by positivity]

end AH.Census.Group.Heat.Motion
