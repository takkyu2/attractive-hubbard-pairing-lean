module

public import Pairing.ThinDraw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform exponential charge for disjoint groups of occupied names -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)
local notation "L₀" => law I hp

variable {U : J → Finset I} {c : ℝ}

theorem factor (hs : Set.PairwiseDisjoint (S : Set J) U) (a c : ℝ) :
    L₀ (fun x => Real.exp ((S.card:ℝ)*c) * Real.exp (a * count (S.biUnion U) x)) =
      ∏ j ∈ S, (Real.exp c * (1-p+p*Real.exp a)^(U j).card) := by
  rw [Mean.scale,exponential,card_biUnion hs,Real.exp_nat_mul,prod_mul_distrib,
    prod_const,prod_pow_eq_pow_sum]

theorem charge (hs : Set.PairwiseDisjoint (S : Set J) U)
    (P : J → (I → Bool) → Prop)
    (he : ∀ j ∈ S, ∀ x, P j x → 0 ≤ c + a * count (U j) x)
    (ha : 1-p+p*Real.exp a ≤ Real.exp b)
    (hh : ∀ j ∈ S, Real.exp (c+(U j).card*b) ≤ T) :
    L₀ (fun x => bit (∀ j ∈ S, P j x)) ≤ T^S.card := by
  have h : 0 ≤ 1-p+p*Real.exp a :=
    add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 (Real.exp_pos _).le)
  refine le_trans ((L₀).mono ?_) ((factor hp hs a c).trans_le ?_)
  · intro x
    by_cases hx : ∀ j ∈ S, P j x
    · rw [bit_true hx,← Real.exp_add,Real.one_le_exp_iff]
      have h₁ := sum_nonneg (s := S) fun j hj => he j hj x (hx j hj)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
      unfold count at *
      rw [sum_biUnion hs]
      exact h₁
    rw [bit_false hx]
    positivity
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j hj => le_trans ?_ (hh _ hj)
  rw [Real.exp_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h ha _) (Real.exp_pos _).le

end AH.Thinning
