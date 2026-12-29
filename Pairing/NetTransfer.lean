module

public import Pairing.NetValid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the paid contact channels to arbitrary subfamilies -/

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
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U

variable {π r : ℝ} {N : ℕ} {σ₉ C₁ D₂ : ℝ} {plan : NetPlan I X V} {anchor : X}
local notation "g₈" => regime I N σ₉
local notation "T₉" => allowance I N σ₉
local notation "a₈" => ((runway I N σ₉)^2)
local notation "u₁" => (v₀ ∘ w.first)
local notation "u₂" => (v₀ ∘ w.second)
local notation "Ξ₈" => (plan.Valid u₁ u₂ σ₉)
local notation "Ξ₉" => (channel w e δ F c S D L a₁ a₂ z₀ Y₂ G N σ₉ C₁)

variable {ι' : Type} [Fintype ι'] {x₀ : ι' ↪ X} {o₀ : ι' → X} {v : ι' → Word V I}
local notation "ℛ" => readWord e δ F c S D T L a₁ a₂ z₀
local notation "ℛ₁" => (fun j => ℛ (x₀ j) ∘ w.first)
local notation "ℛ₂" => (fun j => ℛ (x₀ j) ∘ w.second)
local notation "ℛ₉" => (permission I N σ₉)

omit [Fintype ι] [Fintype P] [Fintype Q] [Fintype B]
  [Nonempty J] [Fintype J] in
theorem channel_read (hx : ∀ j, x₀ j ∈ Y₁) (hf : (∀ j, confined e I F c S D L a₁ a₂ z₀ Y₂ (x₀ j) T))
    (hv : Ξ₈) (he : ∀ j, ∑ x ∈ Y₁, Ξ₉ plan j x T ≤ T₉)
    (hb : Broad I N σ₉ D₂) (hs : Scanning I N C₁) {Z₀ : ℝ} (hz : Z₀ ≤ C₁*σ₉)
    (ho : ∀ j, o₀ j = plan.origin (x₀ j) + plan.shift (ℛ₁ j) (ℛ₂ j))
    (hw : ∀ j, v j = plan.path (ℛ₁ j) (ℛ₂ j)) :
    Motion.cheap G o₀ v g₈ plan.clock plan.ticks a₈ Z₀ ℛ₉ :=
  scope_read w plan.path plan.shift plan.origin hv.nonneg hx hf ho hw he hb hs hv.positive hz

end AH.Census.Group
