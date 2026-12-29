module

public import Pairing.ThinLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An arrival lower bound and an origin upper bound suffice before testing -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)
local notation "L₀" => law I hp

variable {Λ : Type} {ν : Mean Λ} {α : Λ → I → Bool} {π : I → C}
    {U : Ω → C → Finset I} {A : Ω → Finset I} {Y : Ω → Finset C}
local notation "μ₁" => Fibre.Lane.Edition.mixLaw ν μ
local notation "Q₁" => Localized d r π U

variable {o : Ω} {c : C} {x : I → Bool} {V : Finset I}

variable [Fintype C]

def Populated (d : C → C → ℕ) (r : ℕ) (π : I → C) (A : Ω → Finset I)
    (U : Ω → C → Finset I) (Y : Ω → Finset C) (M κ : ℝ) :=
  ∀ o c, c ∉ Y o → U o c ⊆ A o ∧ M ≤ ((U o c).card:ℝ) ∧
    ((neighbors d r π A o c).card:ℝ) ≤ κ*M

theorem retain (hh : 0 < H) (hm : 4*H ≤ M)
    (ht : independent ν (frequency_ok hh hm) α)
    (h : Q₁) (hd : Measure d) (hq : 0 ≤ q)
    (ha : Real.exp (-H) ≤ (tighten (tighten q))^(r+1))
    (hf : Rare μ d Y (tighten q)) (hp' : Populated d r π A U Y M κ) :
    Rare μ₁ d (fun z => Y z.1 ∪ scarce π A U H (limit κ H) α z) q := by
  have hv := ht.loss (frequency_ok hh hm) h hd
    (show 0 ≤ tighten q by unfold tighten; positivity) ha H (limit κ H) A μ
  refine ((hf.withDraw ν).union hv hq).down fun z c hc => ?_
  by_cases hy : c ∈ Y z.1
  · exact mem_union_left _ hy
  obtain ⟨h₁,h₂,h₃⟩ := hp' _ _ hy
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_union.mp hc).resolve_left hy,prepared hh hm h₁ h₂ h₃⟩)

theorem independent.second (ν : Mean Λ) : independent (Fibre.Lane.Edition.mixLaw L₀ ν) hp Prod.snd :=
  fun F => ν.const (L₀ F)

end AH.Thinning
