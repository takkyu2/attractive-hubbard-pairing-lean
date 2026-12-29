module

public import Pairing.ScopeSurvey
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # From all accepted electronic tests to the collective bridge condition -/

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
local notation "Y" => dilate t U
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable {O : Type} [Fintype O] {d : O → ℕ} {u : O → ℝ}
  (path : Word V I → Word W I → Word O I) (shift : Word V I → Word W I → X)
  {p : I → ℝ} {T₁ r a₀ : ℝ}

variable {A : Gauge} {k l : ℕ} (ρ : X ≃ X)

local notation "Θ" => ∑ b, u b
local notation "𝒯" => charges w e δ F c S D L a₁ a₂ z₀ Y₂

variable {N : ℕ} {σ₉ C₁ D₂ : ℝ}
local notation "g₈" => regime I N σ₉
local notation "k₉" => netRadius I N C₁
local notation "l₉" => netPitch I N σ₉
local notation "T₉" => allowance I N σ₉
local notation "a₈" => (runway I N σ₉)^2

local notation "N₀" => (Nodes I k₉ × Nodes I k₉)
local notation "𝓝" => (fun j : N₀ => 𝒯 (nodeFee path shift ρ G g₈ d u a₈ l₉ j))
variable {ι' : Type} [Fintype ι'] {x₀ : ι' ↪ X} {o₀ : ι' → X} {v : ι' → Word O I}
local notation "ℛ" => readWord e δ F c S D T L a₁ a₂ z₀
local notation "ℛ₁" => (fun j => ℛ (x₀ j) ∘ w.first)
local notation "ℛ₂" => (fun j => ℛ (x₀ j) ∘ w.second)

omit [Fintype ι] [Fintype V] [Fintype W] [Fintype P] [Fintype Q] [Fintype B]
  [Nonempty J] [Fintype J] in
theorem scope_read (hu : ∀ b, 0 ≤ u b)
    (hx : ∀ j, x₀ j ∈ Y₁)
    (hf : ∀ j, confined e I F c S D L a₁ a₂ z₀ Y₂ (x₀ j) T)
    (ho : ∀ j, o₀ j = ρ (x₀ j) + shift (ℛ₁ j) (ℛ₂ j))
    (hv : ∀ j, v j = path (ℛ₁ j) (ℛ₂ j))

    (he : ∀ j, ∑ x ∈ Y₁, 𝓝 j x T ≤ T₉)
    (hb : Broad I N σ₉ D₂) (hscan : Scanning I N C₁)
    (ht : 0 < Θ) {Z₀ : ℝ} (hz : Z₀ ≤ C₁*σ₉) :
    Motion.cheap G o₀ v g₈ d u a₈ Z₀ (permission I N σ₉) :=
  hb.universal G o₀ v hu ht hscan.range hz (net_read w path shift ρ hu hx hf ho hv he)

end AH.Census.Group
