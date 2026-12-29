module

public import Pairing.SeasonOutlook
public import Pairing.PatrolRush
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential motion price after summing over the buffer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝑊₀" => scanFactor I (bandPrice K₃) (physicalFactor K₃)
local notation "𝑊₁" => (𝑊₀*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)

variable {C Ω : Type} {d : C → C → ℕ} {ξ₈ : Mean Ω} {Q : Ω → C → Prop}
    {a₈ : ℝ} {Y : Ω → Finset C}

variable {C₈ : ℝ}
local notation "𝑉₅" => (bulk 1 (r+1)*Real.exp 1 / v^d₄)
local notation "𝑉₉" => (Outlook I m σ D₈ K₃ v r u₈ p C₈)

local notation "ρ₁" => (bulk 1 (r+1)*(m:ℝ)^2*(w:ℝ)^d₄)

theorem Outlook.many (h : 𝑉₉) {p₀ : ℝ} (hs : Season I K₃ v b₄ q p₀ H r ν m w σ a' A') {j : ℕ} (hj : (j:ℝ) ≤ ρ₁) :
    (j:ℝ)*(Real.exp 1*(𝑊₁*rushFee I m σ)) ≤ Real.exp (-(m:ℝ)) := by
  have hh := h.review.scale
  have hd : d₄ ≤ 3 := by have := hh.dim; omega
  have hv := hs.plan.pos
  have hc : 0 ≤ 𝑉₅ := by unfold bulk; positivity
  have hx : (j:ℝ)*Real.exp 1 ≤ 𝑉₅*(m:ℝ)^2*σ^d₄ := by
    rw [hs.span,mul_pow]
    refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    field_simp
  exact hh.broad.exponential hd hh.high hc (Real.exp_pos _).le (Nat.cast_nonneg _)
    h.motion hx (hs.width_price h.review.width).2

end AH.Mosaic.Atlas
