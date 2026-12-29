module

public import Pairing.MotionUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact second-moment comparison between walks with different rates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}

def ratioRates (r s : Dir I → ℝ) (j : Dir I) := r j^2/s j

def tariff (r s : Dir I → ℝ) := ∑ j, (r j-s j)^2/s j

theorem square_price (hs : ∀ j, 0 < s j) (r : Dir I → ℝ) :
    tariff r s = intensity (ratioRates r s) - 2*intensity r + intensity s := by
  rw [tariff,intensity,intensity,intensity,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    have := hs j
    unfold ratioRates
    field_simp
    ring

theorem chance_price (hs : ∀ j, 0 < s j) (r : Dir I → ℝ) (t : ℝ) (v : Option (Dir I)) :
    (chance r t v)^2 = chance s t v * (Real.exp (t*tariff r s) * chance (ratioRates r s) t v) := by
  have h : Real.exp (-(intensity r)*t)^2 = Real.exp (-(intensity s)*t) *
      (Real.exp (t*tariff r s)*Real.exp (-(intensity (ratioRates r s))*t)) := by
    rw [square_price hs,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast
    congr 1
    ring
  unfold chance
  rw [mul_pow,h]
  cases v with
  | none => simp
  | some j =>
    have := hs j
    simp only [Option.elim,ratioRates]
    field_simp

variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem law_price (hs : ∀ j, 0 < s j) (r : Dir I → ℝ) (w : Word B I) :
    law r u w ^ 2 = law s u w * (Real.exp (Θ*tariff r s) * law (ratioRates r s) u w) := by
  simp only [law,← prod_pow,chance_price hs,prod_mul_distrib,← Real.exp_sum,← Finset.sum_mul]

theorem cs_price (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 < s j) (hu : ∀ b, 0 ≤ u b)
    (P : Word B I → Prop) :
    (∑ w, if P w then law r u w else 0)^2 ≤
      (∑ w, if P w then law s u w else 0) *
        (Real.exp (Θ*tariff r s) * ∑ w, if P w then law (ratioRates r s) u w else 0) := by
  let f (w) := Real.sqrt (law s u w)
  let g (w) := Real.sqrt (Real.exp (Θ*tariff r s) * law (ratioRates r s) u w)
  have hf (w) : f w ^ 2 = law s u w := Real.sq_sqrt (law_nn (fun j => (hs j).le) hu w)
  have hg (w) : g w ^ 2 = Real.exp (Θ*tariff r s) * law (ratioRates r s) u w :=
    Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le
      (law_nn (fun j => div_nonneg (sq_nonneg _) (hs j).le) hu w))
  have he (w) : f w * g w = law r u w := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (law_nn hr hu w)).mp
    rw [mul_pow,hf,hg,law_price hs]
  simp only [← sum_filter]
  have h := sum_mul_sq_le_sq_mul_sq (univ.filter P) f g
  simp only [hf,hg,he,← Finset.mul_sum] at h
  exact h

end AH.Census.Group.Heat.Motion
