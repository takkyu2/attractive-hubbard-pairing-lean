module

public import Pairing.PickViews
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same test of both words in all three readings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {n l' m' : ℕ} {X I J C B ι : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype ι] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : ι → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ θ γ : ℝ} {x y : ι → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {f : X → Word V I → Word W I → ℝ} {T : Record X (side n)}
local notation "Y" => dilate t U

variable {π r : ℝ} {test : Word V I → Word W I → Prop}
local notation "φ₇" => flagged w e δ F c S D L a₁ a₂ z₀ Y₂

variable {d : V → ℕ} {d' : W → ℕ} {α₀ b : ℝ}
local notation "φ₈" => flagged w.afterView e δ F c S D L a₁ a₂ z₀ Y₂

variable {p : Word V I → Prop} {q : Word W I → Prop} {a₈ b₈ : ℝ}
local notation "φ₉" => flagged w.before e δ F c S D L a₁ a₂ z₀ Y₂
local notation "ρ₁" => (fun m : Word (V ⊕ W) I => p (m ∘ Sum.inl) ∧ q (m ∘ Sum.inr))
local notation "ρ₂" => (φ₇ (fun m n => ¬(p m ∧ q n)))
local notation "ρ₃" => (φ₈ (fun m _ => ¬(ρ₁ m ∧ True)))
local notation "ρ₄" => (φ₉ (fun _ m => ¬(True ∧ ρ₁ m)))

omit [Fintype ι] [Fintype B] [Nonempty J] [Fintype J] [Fintype V] [Fintype W]
    [Fintype P] [Fintype Q] in
theorem rejoin_rear : ρ₃ = ρ₂ := by
  funext x T
  simp only [flagged,and_true]
  rfl

omit [Fintype ι] [Fintype B] [Nonempty J] [Fintype J] [Fintype V] [Fintype W]
    [Fintype P] [Fintype Q] in
theorem rejoin_front : ρ₄ = ρ₂ := by
  funext x T
  simp only [flagged,true_and]
  rfl

end AH.Census.Group
