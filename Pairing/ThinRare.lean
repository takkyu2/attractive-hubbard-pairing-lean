module

public import Pairing.ThinSelect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous cell supply losses from the preliminary thinning in the electronic ensemble -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)

variable {Λ : Type} {ν : Mean Λ} {α : Λ → I → Bool} {π : I → C}
    {U : Ω → C → Finset I} {A : Ω → Finset I} {Y : Ω → Finset C}
local notation "μ₁" => Fibre.Lane.Edition.mixLaw ν μ
local notation "Q₁" => Localized d r π U
local notation "θ" => independent ν hp α

variable {o : Ω} {c : C} {x : I → Bool} {V : Finset I}
local notation "Q₃" => Ready d r π A U p a H N

variable [Fintype C]

def scarce (π : I → C) (A : Ω → Finset I) (U : Ω → C → Finset I)
    (H : ℝ) (N : ℕ) (α : Λ → I → Bool) (z : Ω × Λ) :=
  univ.filter fun c => (((U z.1 c) ∩ selected π N (A z.1) (α z.2)).card:ℝ) < H

theorem independent.loss (ht : θ) (h : Q₁) (hd : Measure d)
    (hq : 0 ≤ q) (ha : Real.exp (-a) ≤ (tighten q)^(r+1))
    (H : ℝ) (N : ℕ) (A : Ω → Finset I) (μ : Mean Ω) :
    Rare (Fibre.Lane.Edition.mixLaw ν μ) d
      (fun z => (scarce π A U H N α z).filter (Ready d r π A U p a H N z.1)) q := by
  have hv : 0 ≤ tighten q := by unfold tighten; positivity
  have hl := (ht.low (μ := μ) hp h hd a H).rare (Real.exp_pos _).le hv ha
  have hh := (ht.high (μ := μ) hp (neighbors_local (A := A) (π := π) (r := r)) hd a N).rare
    (Real.exp_pos _).le hv ha
  refine (hl.union hh hq).down (fun z c hc => ?_)
  obtain ⟨hc,hu⟩ := mem_filter.mp hc
  simp only [mem_union,mem_filter,mem_univ,true_and]
  by_contra! he
  exact (not_le.mpr (mem_filter.mp hc).2) (enough h hu he.1 he.2)

theorem independent.remaining (ht : θ) (h : Q₁) (hd : Measure d)
    (hq : 0 ≤ q) (ha : Real.exp (-a) ≤ (tighten (tighten q))^(r+1))
    (hf : Rare μ d Y (tighten q))
    (he : ∀ o c, c ∉ Y o → Q₃ o c) :
    Rare μ₁ d (scarce π A U H N α) q := by
  have hm := ht.loss hp h hd (show 0 ≤ tighten q by unfold tighten; positivity) ha H N A μ
  refine ((hf.withDraw ν).union hm hq).down fun z c hc => ?_
  by_cases hy : c ∈ Y z.1
  · exact mem_union_left _ hy
  exact mem_union_right _ (mem_filter.mpr ⟨hc,he _ _ hy⟩)

end AH.Thinning
