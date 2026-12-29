module

public import Pairing.Edition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No multiplicity when the external record and its completion can both be recovered -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}

omit [Fintype X] [AddCommGroup X] [Fintype I] in
theorem merge_records {α : J → Type} {Z : Type} [Fintype J] [∀ j, Fintype (α j)]
    [Fintype Ω] [Fintype Z] (draw : J → Ω) (paint : ∀ j, α j → Z) (ok : ∀ j, α j → Prop)
    (own : ∀ j a a', ok j a → ok j a' → paint j a = paint j a' → a = a')
    (ext : ∀ j j' a a', ok j a → ok j' a' → draw j = draw j' → paint j a = paint j' a' → j = j')
    (F : Ω → Z → ℝ) :
    (∑ j, ∑ a, if ok j a then F (draw j) (paint j a) else 0) =
      ∑ x, ∑ z, if ∃ j, draw j = x ∧ ∃ a, ok j a ∧ paint j a = z then F x z else 0 := by
  let u : (Σ j, α j) → Ω × Z := fun p => (draw p.1,paint p.1 p.2)
  let S := univ.filter fun p : Σ j, α j => ok p.1 p.2
  have hu : Set.InjOn u S := by
    rintro ⟨j,a⟩ ha ⟨k,b⟩ hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    have h₃ : draw j = draw k := congrArg Prod.fst he
    have h₄ : paint j a = paint k b := congrArg Prod.snd he
    have h₅ := ext j k a b h₁ h₂ h₃ h₄
    subst k
    rw [own j a b h₁ h₂ h₄]
  have he : S.image u = univ.filter fun p : Ω × Z =>
      ∃ j, draw j = p.1 ∧ ∃ a, ok j a ∧ paint j a = p.2 := by
    ext ⟨x,z⟩
    simp only [S,u,mem_image,mem_filter,mem_univ,true_and,Sigma.exists,Prod.mk.injEq]
    constructor
    · rintro ⟨j,a,ha,hx,hz⟩
      exact ⟨j,hx,a,ha,hz⟩
    rintro ⟨j,hx,a,ha,hz⟩
    exact ⟨j,a,ha,hx,hz⟩
  have ht := sum_image (f := fun p : Ω × Z => F p.1 p.2) hu
  rw [he] at ht
  simpa only [S,u,sum_filter,Fintype.sum_sigma,Fintype.sum_prod_type] using ht.symm

end AH.Fibre.Lane
