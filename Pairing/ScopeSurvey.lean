module

public import Pairing.ScopeLoad
public import Pairing.NetTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The electronic charge of each node at the realized scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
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
    {f : X → Word V I → Word W I → ℝ} {o : ι → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))

include z s hm he h₀ hs hL hl ha hc

variable {O : Type} [Fintype O] {d : O → ℕ} {u : O → ℝ}
  (path : Word V I → Word W I → Word O I) (shift : Word V I → Word W I → X)
  {p : I → ℝ} {T₁ r a₀ : ℝ}
local notation "Π₀" => (Heat.price I (∑ j, v₀ (w.first j)) (Heat.bias σ) *
    Heat.price I (∑ j, v₀ (w.second j)) (Heat.bias σ))
local notation "P₀" => perSeed I H η R Y ν Δ σ r

variable {A : Gauge} {k l : ℕ} (ρ : X ≃ X)
local notation "Θ" => ∑ b, u b
local notation "𝒯" => charges w e δ F c S D L a₁ a₂ z₀ Y₂
local notation "D₁" => Fintype.card I

variable {N : ℕ} {σ₉ C₁ D₂ : ℝ}
local notation "g₈" => regime I N σ₉
local notation "k₉" => netRadius I N C₁
local notation "l₉" => netPitch I N σ₉
local notation "T₉" => allowance I N σ₉
local notation "γ₉" => modifier I N σ₉
local notation "a₈" => (runway I N σ₉)^2

local notation "N₀" => (Nodes I k₉ × Nodes I k₉)
local notation "𝓝" => (fun j : N₀ => 𝒯 (nodeFee path shift ρ G g₈ d u a₈ l₉ j))

omit [Fintype ι] in
set_option maxHeartbeats 680000 in
theorem Survey.scale_charge (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r)
    (hI : D₁ = 2 ∨ D₁ = 3) (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (hu' : ∀ b, u b ≤ 1) (hw : samples path (v₀ ∘ w.first) (v₀ ∘ w.second) u)
    (hb : Broad I N σ₉ D₂) (hscan : Scanning I N C₁) (ht : Θ ≤ 4*σ₉^2)
    (hcost : P₀*Π₀*σ₉^2 ≤ limitDensity I * fill I N) (j : N₀) :
    Collection.Touch δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E
      (𝓝 j) (Heat.bias σ) r γ₉ T₉ 𝓢 := by
  refine z.net_charge w s hm he h₀ hs hL hl ha hc path shift ρ hy hr
    hb.modifier_nn hI hd hu hu' hw (ht.trans_lt regime_long)
    ?_ (one_le_pow₀ (by linarith only [hb.low] : 1 ≤ runway I N σ₉))
    (hb.screen ht hscan.cap) ?_ j
  · simp only [regime]; positivity
  exact hb.budget ht (perSeed_nn _ _ _ _ _ _ _ _ hr)
    (mul_nonneg (price_pos ..).le (price_pos ..).le) hcost

end AH.Census.Group
