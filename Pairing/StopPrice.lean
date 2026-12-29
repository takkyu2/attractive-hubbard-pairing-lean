module

public import Pairing.StopFront
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Disjoint stopped words have total subprobability at most one -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Stopping
open Records

variable {B V : Type} {S T : Finset B} {w w' : B → V}
  {P Q : B → V → ℝ}

variable [Fintype B] [Fintype V] {D : Finset (Stem B V)}

def Subprob (P : B → V → ℝ) := (∀ b v, 0 ≤ P b v) ∧ (∀ b, ∑ v, P b v ≤ 1)

omit [Fintype B] in
theorem Subprob.complete (hp : Subprob P) (v₀ : V) :
    ∃ Q : B → V → ℝ, (∀ b v, P b v ≤ Q b v) ∧ ∀ b, ∑ v, Q b v = 1 := by
  refine ⟨fun b v => P b v + if v = v₀ then 1-∑ x, P b x else 0,?_,?_⟩
  · intro b v
    exact le_add_of_nonneg_right (by split; exact sub_nonneg.mpr (hp.2 _); exact le_rfl)
  intro b
  simp [sum_add_distrib]

theorem Front.price (hd : Front D) (hp : Subprob P) (v₀ : V) :
    ∑ p ∈ D, prefixMass P p ≤ 1 := by
  obtain ⟨Q,hQ,he⟩ := hp.complete v₀
  have h₁ : ∀ b v, 0 ≤ Q b v := fun b v => (hp.1 _ _).trans (hQ b v)
  apply le_trans _ (normalized he).le
  apply le_trans _ ((hd.all Q).le.trans (sum_le_sum fun w _ => by
    split; exact le_rfl; exact bill_nn h₁ w))
  simp only [he,prod_const_one,mul_one]
  exact sum_le_sum fun p _ =>
    prod_le_prod₀ (fun _ _ => hp.1 _ _) (fun _ _ => hQ _ _)

theorem Front.union (hd : Front D) (hp : Subprob P) :
    ∑ w, (if present D w then bill P w else 0) ≤ ∑ p ∈ D, prefixMass P p := by
  rw [← hd.all]
  apply sum_le_sum
  intro p _
  exact mul_le_of_le_one_right (prefix_nn hp.1 p)
    (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => hp.1 _ _) fun b _ => hp.2 b)

variable {f : B → V → ℝ} {a : ℝ}

def charged (P : B → V → ℝ) (f : B → V → ℝ) (b : B) (v : V) := P b v * Real.exp (f b v)

theorem Front.exponential (hd : Front D) (hp : Subprob P) (v₀ : V)
    (hf : ∀ b, ∑ v, P b v * Real.exp (f b v) ≤ 1)
    (ha : ∀ p ∈ D, a ≤ ∑ b ∈ p.1, f b (p.2 b)) :
    ∑ p ∈ D, prefixMass P p ≤ Real.exp (-a) := by
  have h : Subprob (charged P f) :=
    ⟨fun b v => mul_nonneg (hp.1 b v) (Real.exp_pos _).le,hf⟩
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),Finset.sum_mul]
  apply le_trans _ (hd.price h v₀)
  refine sum_le_sum fun p hp' => ?_
  rw [prefixMass,prefixMass]
  simp only [charged,prod_mul_distrib,← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ha _ hp')) (prefix_nn hp.1 p)

end AH.Census.Stopping
