module

public import Pairing.BridgeWord
public import Pairing.FundedCuts

/-! # Smeared density transfer for the walk programs of a single prepared scan -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {p : Fin l → X → ℝ} {u : ℕ}
local notation "𝒲" => Scripts (Fin l) B I
local notation "𝒮" => Fin l → X
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*l*Δ +
    walkError (Fintype.card I) l M K Z'.card H η R (L*(dt (side n)*τ₀)) (dilate t U)
      (dt (side n)*(β*U/2))))

set_option maxHeartbeats 1000000 in
theorem Survey.integrate (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (hf : fundedLaw δ t U μ β i p r ε θ (side n))
    (hu : u ≤ long l 0 θ (side n)) (hz : faceSlots u (short θ (side n)) z₁ z₂)
    (P : 𝒮 → 𝒮 → 𝒲 → ℝ) (hp : ∀ x y s, 0 ≤ P x y s) (hA : 0 ≤ A)
    (hF : ∀ x y, bridgeSum D δ τ₀ x y (P x y) ≤ A * Supply.law p x * Supply.law p y) :
    ∑ x, ∑ y, earnings δ t U μ β i D (P x y) (𝓔 x y) ≤
      κ₁ * (A * (AH.Z δ t U μ β * (2*r^l) + ε)) := by
  have hh := hf hu hz A (fun x y => bridgeSum D δ τ₀ x y (P x y)) hA hF
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (show 0 ≤ κ₁ from z.surcharge _ _))
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  have hxy := z.mean (x := x) (y := y)
    (Z := Z) (Z' := Z') (i := i) (G := G) (c := c) (α₁ := α₁) (α₂ := α₂) (z₁ := z₁) (z₂ := z₂)
    (P x y) (hp x y)
  rw [Fintype.card_fin] at hxy
  exact hxy

set_option maxHeartbeats 1000000 in
theorem Survey.independent (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (hf : fundedLaw δ t U μ β i p r ε θ (side n))
    (hu : u ≤ long l 0 θ (side n)) (hz : faceSlots u (short θ (side n)) z₁ z₂)
    (P : Fin l → Word B I → ℝ) (hp : ∀ j s, 0 ≤ P j s) (A : Fin l → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hF : ∀ j x y, bridgeWord D δ τ₀ x y (P j) ≤ A j * p j x * p j y) :
    ∑ x, ∑ y, earnings δ t U μ β i D (fun s => ∏ j, P j (s j)) (𝓔 x y) ≤
      κ₁ * ((∏ j, A j) * (AH.Z δ t U μ β * (2*r^l) + ε)) := by
  refine z.integrate hf hu hz (fun _ _ s => ∏ j, P j (s j))
    (fun _ _ _ => prod_nonneg fun j _ => hp j _) (prod_nonneg fun j _ => hA j) ?_
  intro x y
  rw [bridge_product,Supply.law,Supply.law,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun j _ => bridge_nn z.positive_time (hp j))
    (fun j _ => hF j (x j) (y j))

end AH.Census.Group
