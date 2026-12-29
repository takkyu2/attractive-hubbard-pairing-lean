module

public import Pairing.FanStep
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Pay for all nearest neighbours with the same net test -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}
local notation "Δ₀" => (Option (Dir I))
local notation "J₁" => (J × Δ₀)
local notation "f₁" => (fun j => z₀ j - x)
local notation "z₁" => (expand f₁ δ)
local notation "v₁" => (shadowWord v)
local notation "z₂" => (mirror z₁ v₁ δ (y-x))
local notation "g₁" => (fun j => z₀ j - b)
local notation "g₂" => (fun j => c' - z₀ j - dest δ (v j))
local notation "n₀" => (Fintype.card Δ₀:ℝ)

local notation "𝒱" => ticket g A d u a (speed ξ Θ)

omit [NeZero L] in
theorem price_fan (hξ : ∀ i, |(ξ i:ℝ)| ≤ Z)
    (h₀ : cheap g z₀ v A d u a Z E)
    {o : J₁ → X} {Y : Δ₀ → X} (hy : ∀ e, inBox g Z (Y e))
    (ho : ∀ j e, o (j,e) = z₀ j + Y e) :
    ∑ j, 𝒱 (o j) (v₁ j) ≤ n₀ * E := by
  rw [Fintype.sum_prod_type,sum_comm]
  have hb (i : Δ₀) : ∑ j, 𝒱 (o (j,i)) (v₁ (j,i)) ≤ E := by
    obtain ⟨l,hl,hv⟩ := hy i
    have he := h₀ l ξ hv hξ
    simpa only [hl,ho,shadowWord] using he
  exact (sum_le_sum fun i _ => hb i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

omit [NeZero L] in
theorem price_out (hξ : ∀ i, |(ξ i:ℝ)| ≤ Z+1)
    (hx : inBox g Z (b-x))
    (h₀ : cheap g g₁ v A d u a (Z+1) E) :
    ∑ j, 𝒱 (z₁ j) (v₁ j) ≤ n₀ * E := by
  refine price_fan g g₁ v hξ h₀ (Y := fun e => b-x+direction δ e)
    (fun e => inBox.add_step g hx e) ?_
  intro j e
  dsimp only [expand]
  abel

omit [NeZero L] in
theorem price_in (hξ : ∀ i, |(ξ i:ℝ)| ≤ Z+1)
    (hy : inBox g Z (c'-y))
    (h₀ : cheap g g₂ v A d u a (Z+1) E) :
    ∑ j, 𝒱 (z₂ j) (v₁ j) ≤ n₀ * E := by
  refine price_fan g g₂ v hξ h₀ (Y := fun e => -(c'-y+direction δ e))
    (fun e => inBox.neg g (inBox.add_step g hy e)) ?_
  intro j e
  dsimp only [mirror,expand,shadowWord]
  abel

end AH.Census.Group.Heat.Motion
