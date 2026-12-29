module

public import Pairing.NetSelect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging functions for all readings of the central net -/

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
    {V P Q : Type} [Fintype V] [Fintype P] [Fintype Q]
    (w : Heat.Windows V V P Q B) {σ θ γ : ℝ} {x y : ι → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {f : X → Word V I → Word V I → ℝ} {o : ι → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable {π r : ℝ} {N : ℕ} {σ₉ C₁ D₂ : ℝ} {plan : NetPlan I X V} {anchor : X}
local notation "k₉" => netRadius I N C₁
local notation "T₉" => allowance I N σ₉
local notation "γ₉" => modifier I N σ₉
local notation "N₀" => (Nodes I k₉ × Nodes I k₉)
local notation "u₁" => (v₀ ∘ w.first)
local notation "u₂" => (v₀ ∘ w.second)
local notation "Ξ₈" => (plan.Valid u₁ u₂ σ₉)
local notation "Π₀" => (Heat.price I (∑ j, v₀ (w.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.second j)) (Heat.bias σ))
local notation "P₀" => perSeed I H η R Y ν Δ σ r

def channel (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (L : ℕ) (a₁ a₂ z₀ : Fin (side n)) (Y₂ : Finset X)
    (G : Spectral.Grid δ (side l')) (N : ℕ) (σ₉ C₁ : ℝ) (plan : NetPlan I X V)
    (j : Nodes I (netRadius I N C₁) × Nodes I (netRadius I N C₁)) :=
  charges w e δ F c S D L a₁ a₂ z₀ Y₂ (nodeFee plan.path plan.shift plan.origin G
    (regime I N σ₉) plan.clock plan.ticks ((runway I N σ₉)^2) (netPitch I N σ₉) j)

local notation "Ξ₉" => (channel w e δ F c S D L a₁ a₂ z₀ Y₂ G N σ₉ C₁)

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))

include z s hm he h₀ hs hL hl ha hc

omit [Fintype ι] in
set_option maxHeartbeats 1100000 in
theorem Survey.channel_charge (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r) (hcost : P₀*Π₀ ≤ π)
    (hπ : π*σ₉^2 ≤ limitDensity I*fill I N)
    (hI : Fintype.card I = 2 ∨ Fintype.card I = 3)
    (hb : Broad I N σ₉ D₂) (hscan : Scanning I N C₁) (hv : Ξ₈) (j : N₀) :
    Collection.Touch δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E
      (Ξ₉ plan j) (Heat.bias σ) r γ₉ T₉ 𝓢 :=
  z.scale_charge w s hm he h₀ hs hL hl ha hc plan.path plan.shift plan.origin hy hr hI
    hv.order hv.nonneg hv.small hv.read hb hscan hv.width
    ((mul_le_mul_of_nonneg_right hcost (sq_nonneg σ₉)).trans hπ) j

end AH.Census.Group
