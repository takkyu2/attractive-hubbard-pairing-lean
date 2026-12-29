module

public import Pairing.Excess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous exponential tails, with separate weights in each region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Excess
open Heat.Motion


variable {C X Ω : Type} [Fintype C] {W : Ω → ℝ} {D E : Finset Ω} {a t : ℝ}
    {f : C → X → Ω → ℝ} {p : C → X → ℝ} {Y : C → Finset X}

def records (W : Ω → ℝ) (D : Finset Ω) (f : C → X → Ω → ℝ) (V : C → Finset X) :=
  ∑ ω ∈ D, (∏ c, ∏ i ∈ V c, f c i ω) * W ω

def present (D : Finset Ω) (f : C → X → Ω → ℝ) (V : C → Finset X) :=
  ∃ ω ∈ D, ∀ c, ∀ x ∈ V c, f c x ω ≠ 0

def gains (γ : C → ℝ) (f : C → X → Ω → ℝ) (c : C) (x : X) (ω : Ω) :=
  gainTest (γ c) (f c x ω)

theorem simultaneous (γ : C → ℝ)
    (hw : ∀ ω, 0 ≤ W ω) (he : E ⊆ D) (ha : 0 ≤ a)
    (hp : ∀ c i, 0 ≤ p c i) (h : ∀ V : C → Finset X, (∀ c, V c ⊆ Y c) →
      present D (gains γ f) V →
      records W D (gains γ f) V ≤ a * ∏ c, ∏ i ∈ V c, p c i)
    (hf : ∀ ω ∈ E, t ≤ ∑ c, γ c * ∑ i ∈ Y c, f c i ω) :
    ∑ ω ∈ E, W ω ≤ a * Real.exp ((∑ c, ∑ i ∈ Y c, p c i) - t) := by
  let S := univ.sigma Y
  let F (i : Σ _ : C, X) ω := γ i.1 * f i.1 i.2 ω
  let P (i : Σ _ : C, X) := p i.1 i.2
  have hs : ∑ i ∈ S, P i = ∑ c, ∑ i ∈ Y c, p c i := by rw [show S = _ from rfl,sum_sigma]
  rw [← hs,← one_mul t]
  refine large (f := F) hw he ha zero_le_one (fun i => hp _ _) ?_ ?_
  · intro U hu
    let V (c) := (Y c).filter fun x => (⟨c,x⟩ : Σ _ : C, X) ∈ U
    have eq : U = univ.sigma V := by
      ext ⟨c,x⟩
      simp only [V,mem_sigma,mem_univ,true_and,mem_filter]
      exact ⟨fun h => ⟨(mem_sigma.mp (hu h)).2,h⟩,And.right⟩
    have hh : term W D (factor 1 F) U = records W D (gains γ f) V := by
      unfold term records
      rw [eq]
      simp only [prod_sigma,factor,F,Heat.Motion.gainTest,gains,one_mul]
    rw [hh,eq,prod_sigma]
    by_cases h₀ : present D (gains γ f) V
    · exact h V (fun c => filter_subset ..) h₀
    unfold present at h₀
    push Not at h₀
    have h₁ : records W D (gains γ f) V = 0 := by
      apply sum_eq_zero
      intro ω hω
      obtain ⟨c,x,hx,hg⟩ := h₀ ω hω
      rw [prod_eq_zero (mem_univ c) (prod_eq_zero hx hg),zero_mul]
    rw [h₁]
    exact mul_nonneg ha (prod_nonneg fun c _ => prod_nonneg fun x _ => hp c x)
  intro ω hω
  simp only [S,F,sum_sigma,← mul_sum]
  exact hf _ hω

end AH.Census.Group.Excess
