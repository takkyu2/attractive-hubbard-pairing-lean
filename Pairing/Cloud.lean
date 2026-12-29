module

public import Pairing.Trigger
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential moments without assuming independence of the selected pairs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon

variable {Ω α : Type} [Fintype α] [Fintype Ω] {C : Ω → Finset α}
  {ρ : Ω → ℝ} {M b : ℝ} {p : α → ℝ}

structure Cloud (C : Ω → Finset α) (ρ : Ω → ℝ) (M : ℝ) (p : α → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ ρ ω
  price : ∀ i, 0 ≤ p i
  cost : ∀ P : Finset α, (∑ ω ∈ univ.filter fun ω => P ⊆ C ω, ρ ω) ≤ M * ∏ i ∈ P, p i

variable (g : Cloud C ρ M p)
include g

omit [Fintype α] in
theorem Cloud.nn : 0 ≤ M := by
  have h := g.cost ∅
  rw [prod_empty,mul_one] at h
  exact le_trans (sum_nonneg fun _ _ => g.nonneg _) h

theorem Cloud.generating (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ ω, ρ ω * ∏ i ∈ C ω, (1 + f i)) ≤ M * ∏ i, (1 + p i * f i) := by
  have he (ω) : ∏ i ∈ C ω, (1 + f i) =
      ∑ P : Finset α, if P ⊆ C ω then ∏ i ∈ P, f i else 0 := by
    rw [prod_one_add,← sum_filter]
    congr 1
    ext P
    simp
  simp only [he,prod_one_add,prod_mul_distrib,Finset.mul_sum]
  rw [sum_comm]
  have hu : (univ : Finset α).powerset = univ := by ext; simp
  rw [hu]
  refine sum_le_sum fun P _ => ?_
  have hh := mul_le_mul_of_nonneg_right (g.cost P) (prod_nonneg (s := P) fun i _ => hf i)
  rw [mul_assoc] at hh
  refine le_trans ?_ hh
  rw [Finset.sum_mul,sum_filter]
  exact le_of_eq (sum_congr rfl fun ω _ => by by_cases h : P ⊆ C ω <;> simp [h])

theorem Cloud.moment (hb : 1 ≤ b) (f : α → ℕ) :
    (∑ ω, ρ ω * b^(∑ i ∈ C ω, f i)) ≤
      M * Real.exp (∑ i, p i * (b^(f i)-1)) := by
  have hf (i) : 0 ≤ b^(f i)-1 := sub_nonneg.mpr (one_le_pow₀ hb)
  have hh := g.generating (fun i => b^(f i)-1) hf
  simp only [show ∀ i, 1+(b^(f i)-1) = b^(f i)
    from fun i => by ring,prod_pow_eq_pow_sum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ g.nn)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (mul_nonneg (g.price i) (hf i)))
    fun i _ => (add_comm _ _).le.trans (Real.add_one_le_exp _)

theorem Cloud.tail (hb : 1 ≤ b) (f : α → ℕ) (D : Finset Ω) (r : ℕ)
    (hr : ∀ ω ∈ D, r ≤ ∑ i ∈ C ω, f i) :
    (∑ ω ∈ D, ρ ω) ≤ (M * Real.exp (∑ i, p i * (b^(f i)-1))) / b^r := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  refine le_trans ?_ (g.moment hb f)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun ω _ _ => mul_nonneg (g.nonneg ω) (by positivity)))
  exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (hr ω hω)) (g.nonneg ω)

end AH.Sweep.Beacon
