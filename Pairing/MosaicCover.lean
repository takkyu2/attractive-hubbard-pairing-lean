module

public import Pairing.CropLoss
public import Pairing.MosaicLoss

/-! # Individual paid tests for losses in the actual atlas regions -/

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
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b') (he : ∀ j, F j = c → e j ∈ V)

open Collection
variable {P : Finset (B × B)} {s l z' : ↥P → Fin (side n)} {α ω : ↥P → B}
    {θ' : ↥P → ℝ} {W₁ W₂ : ↥P → Finset (Label m' X)} {U₀ : ↥P → Finset B}

open Mosaic
variable {C₀' : Type} {d' d'' : C₀' → C₀' → ℕ} {u : C₀'}
    {n₀ w m r₀ : ℕ} (U₁ : Atlas I C₀' n₀ d') (o₁ : X)
local notation "π₁" => U₁.locate G o₁ (4*w)
local notation "V₁" => Atlas.area π₁ d'' r₀ u
local notation "V₂" => Atlas.area π₁ d'' (r₀+Atlas.pad m) u
local notation "V₃" => Atlas.area π₁ d'' (r₀+Atlas.pad m+1) u

local notation "Ω₀" => (fun j : ↥P =>
    Ready e δ F c S D t U μ β η K L h i G (α j) (ω j) (s j) (l j) (z' j) k' a (W₁ j) (W₂ j))
include z he

set_option maxHeartbeats 650000 in
theorem Survey.buffered_loss
    (hm₀ : AH.Mosaic.Mesh (side l') n₀ (4*w)) (hd : Veil.Measure d'')
    (hi : ∀ a b, d'' a b ≤ d' a b) (ht₀ : Buffer m w) (ht : H ≤ 8*(w:ℝ)^2)
    (hy : V₃ ⊆ V)
    (hs : ∀ j, Sight G V₃ (s j) (l j) (z' j) (θ' j) (W₁ j) k' Z₁)
    (hh : ∀ j, (D (α j)).stop = (D j.val.1).first ∧ (D j.val.2).stop = (D (ω j)).first)
    (hb : ∀ j : ↥P, j.val.1 ≠ j.val.2)
    (hu : ∀ m, 2*(Fintype.card I:ℝ)*v₀ m ≤ 1)
    (cov : ∀ j, coversTime D (U₀ j) (s j) (l j))
    (hR : 0 ≤ R) (hm : ∀ j, partTime D (U₀ j) τ₀ ≤
      (((l j).val:ℝ)-(s j).val-L)*(dt (side n)*τ₀)+R)
    (hc : ∀ j, ((1+6*η)^K * Real.exp (ν*partTime D (U₀ j) τ₀ +
      walkError (Fintype.card I) 1 M K (W₂ j).card H η R (L*(dt (side n)*τ₀)) Y
        (dt (side n)*(β*U/2)))) ≤ Real.exp m)
    (h₀ : ∀ T ∈ E, Scan e δ F c S D T K L h)
    (h₁ : ∀ T ∈ E, ∀ b ∈ moving F c D (projected e S T),
      ∀ d ∈ moving F c D (projected e S T), (D b).stop ≤ (D d).first →
        a₁.val < (D b).stop → (D d).first ≤ a₂.val → (b,d) ∈ P)
    (h₂ : ∀ T ∈ E, ∀ j, Ω₀ j T)
    (hf : ∀ T ∈ E, roaming e I F c S D L a₁ a₂ V₁ V₂ T) :
    FlightCover δ t U μ β H i G M K L a k' Z₁ m' S V D P (Real.exp (-(200*(m:ℝ)))) E := by
  refine z.loss_cover he (Atlas.area_mono (Nat.le_add_right ..))
    (Atlas.area_mono (Nat.le_succ _)) hy (fun _ hx _ hy' =>
      U₁.extend_one G o₁ hm₀ hd hi hx hy') ht₀.far (fun _ hx _ hy' =>
      U₁.crossing_length G o₁ hm₀ hd hi hx hy') ht₀.tilt.1 ht₀.tilt.2
    hs hh hb hu cov hR hm (fun j => ht₀.crossing z.hi ht (hc j)) h₀ h₁ h₂ hf

end AH.Census.Group
