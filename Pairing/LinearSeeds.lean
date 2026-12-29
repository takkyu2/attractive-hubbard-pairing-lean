module

public import Pairing.Fares
public import Pairing.HeatBasis
public import Pairing.HeatReach
import Mathlib.Tactic.Positivity

/-! # Linear moment bounds for the labels on an inspected band -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Heat

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {p : Fin l → X → ℝ} {u : ℕ}
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*l*Δ +
    walkError (Fintype.card I) l M K Z'.card H η R (L*(dt (side n)*τ₀)) (dilate t U)
      (dt (side n)*(β*U/2))))

variable {V W P Q : Fin l → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
  [∀ j, Fintype (P j)] [∀ j, Fintype (Q j)] (w : ∀ j, Heat.Windows (V j) (W j) (P j) (Q j) B)
  (o : Fin l → X) {σ q : ℝ}

local notation "v₀" => Heat.ticks D τ₀

set_option maxHeartbeats 1400000 in
theorem Survey.linear_seeds (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (hf : fundedLaw δ t U μ β i (seeds G o q) r ε θ (side n))
    (hu : u ≤ long l 0 θ (side n)) (hz : faceSlots u (short θ (side n)) z₁ z₂)
    (hq : 0 < q) (hq' : 2*q ≤ 1) (hs : 0 < σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*v₀ b ≤ 1)
    (ha : ∀ j, σ^2 ≤ ∑ a, v₀ ((w j).early a))
    (hc : ∀ j, σ^2 ≤ ∑ c, v₀ ((w j).late c))
    (f : ∀ j, Word (V j) I → Word (W j) I → ℝ) (hp : ∀ j m n, 0 ≤ f j m n) :
    ∑ x, ∑ y, earnings δ t U μ β i D
      (fun s => ∏ j, seeded (w j) δ (x j) (o j) (f j) (s j)) (𝓔 x y) ≤
      κ₁ * ((∏ j, linearCost (w j) G v₀ σ q (f j)) * (AH.Z δ t U μ β * (2*r^l) + ε)) := by
  have ht := z.positive_time
  have ht' (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  refine z.integrate hf hu hz
    (fun x _ s => ∏ j, seeded (w j) δ (x j) (o j) (f j) (s j))
    (fun _ _ _ => prod_nonneg fun j _ => seeded_nn (w j) _ _ (hp j) _)
    (prod_nonneg fun j _ => linearCost_nn (w j) G ht' hs hq (hp j)) ?_
  intro x y
  rw [bridge_product,Supply.law,Supply.law,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => bridge_nn z.positive_time
    (seeded_nn (w j) _ _ (hp j))) ?_
  intro j _
  rw [seed_ends]
  exact linear_smoothed (w j) G hq hq' ht' hl hs hL (ha j) (hc j) _ _ _ (hp j)

end AH.Census.Group
