module

public import Pairing.CropJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Using the same band for all partial time intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Spectral Sweep.Beacon Heat Heat.Motion

variable {n l' m' : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : Unit → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V : Finset X} {A : Finset B} {R₀ q r C₀ : ℝ} {b d : B}
    {σ θ γ : ℝ} {x y : Unit → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {o : Unit → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Y" => dilate t U
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b')
include z

theorem Survey.retime {u w : Fin (side n)} (hw : u ≤ w) :
    Survey e δ F S D t U μ β ν η K M L h H D₀ (H+L*(dt (side n)*τ₀)) u w m' k' a Z₁ b' := by
  have ht := z.ht
  have hu := z.hU
  have hβ := z.hβ
  have hh := z.hH
  have h₀ : 0 ≤ dt (side n)*τ₀ := by unfold dt scale; positivity
  refine { z with hR := by positivity, hm := z.hS.trans ?_ }
  have h₁ : (u.val:ℝ) ≤ w.val := Nat.cast_le.mpr hw
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) h₀]

end AH.Census.Group
