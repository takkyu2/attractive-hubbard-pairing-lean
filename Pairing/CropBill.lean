module

public import Pairing.CropRide
public import Pairing.FarEscape

/-! # Erasure cost of an actual observed journey, at arbitrary free rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Spectral Sweep.Beacon Heat Heat.Motion

variable {n l' m' : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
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
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝓑" => Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁
local notation "𝓕" => Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z'
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*partTime D A τ₀ +
      walkError (Fintype.card I) 1 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b') (he : ∀ j, F j = c → e j ∈ V)
    (cov : coversTime D A a₁ a₂) (ha₀ : a₁ ≤ a₂)
    (hR : 0 ≤ R) (hm : partTime D A (β*scale t U) ≤ ((a₂.val:ℝ)-a₁.val-L) *
      (dt (side n)*(β*scale t U)) + R)
include z he cov ha₀ hR hm

open Collection

theorem Survey.flight (hs : 𝓑) (hh : (D α₁).stop = (D b).first)
    (hh' : (D d).stop = (D α₂).first)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hb : b ≠ d)
    (hu : ∀ m, 2*(Fintype.card I:ℝ)*v₀ m ≤ 1)
    (hc : 𝓗 * (Heat.price I H q * Real.exp (-(q*r))) ≤ C₀) :
    CanFly δ t U μ β H i G M K L a k' Z₁ S Z Z' V a₁ a₂
      (C₀ * (debit I (v₀ b) * debit I (v₀ d)))
      (fun x y T => 𝓕 T ∧ r ≤ mileage G (y-x) ∧ tripSeen e I F c S D L Y₂ b d x y T) := by
  intro z₁ z₂ hv x hx y hy
  obtain ⟨g,hg,hg'⟩ := z.journey (α₁ := α₁) (α₂ := α₂) (G := G) (i := i)
    (Z := Z) (Z' := Z') (z₁ := z₁) (z₂ := z₂) (x := repeatOne x) (y := repeatOne y)
    he cov ha₀ hR hm hq hq' hb hu hc
  exact ⟨g,hg,fun T h => hg' T h.2.1 (z.crop hs h.1 hv hh hh' h.2.2)⟩

end AH.Census.Group
