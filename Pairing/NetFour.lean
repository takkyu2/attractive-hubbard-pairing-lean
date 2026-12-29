module

public import Pairing.NetTransfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two endpoints of each half at the collective price -/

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
local notation "d₁" => (fun b => Bin.first (D (w.first b)))
local notation "d₂" => (fun b => Bin.first (D (w.second b)))
local notation "Ξ₇" => (NetPlan.select δ d₁ d₂ u₁ u₂ anchor)
local notation "Ξ₉" => (channel w e δ F c S D L a₁ a₂ z₀ Y₂ G N σ₉ C₁)

variable {ι' : Type} [Fintype ι'] {x₀ : ι' ↪ X} {o₀ : ι' → X} {v : ι' → Word V I}
local notation "ℛ" => readWord e δ F c S D T L a₁ a₂ z₀
local notation "ℛ₁" => (fun j => ℛ (x₀ j) ∘ w.first)
local notation "ℛ₂" => (fun j => ℛ (x₀ j) ∘ w.second)
local notation "ℛ₃" => (fun j => x₀ j - dest δ (ℛ₁ j))
local notation "ℛ₅" => (fun i => x₀ i - anchor)
local notation "ℛ₆" => (fun i => anchor - x₀ i)
local notation "ℛ₇" => (fun i => ℛ₃ i - anchor)
local notation "ℛ₈" => (fun i => anchor - x₀ i - dest δ (ℛ₂ i))
local notation "ℛ₉" => (permission I N σ₉)

omit [Fintype ι] [Fintype P] [Fintype Q] [Fintype B]
  [Nonempty J] [Fintype J] in
set_option maxHeartbeats 1100000 in
theorem four_readings (hx : ∀ j, x₀ j ∈ Y₁) (hf : (∀ j, confined e I F c S D L a₁ a₂ z₀ Y₂ (x₀ j) T))
    (hv : ∀ l, (Ξ₇ l).Valid u₁ u₂ σ₉) (he : (∀ l j, ∑ x ∈ Y₁, Ξ₉ (Ξ₇ l) j x T ≤ T₉))
    (hb : Broad I N σ₉ D₂) (hs : Scanning I N C₁) {Z₀ : ℝ} (hz : Z₀ ≤ C₁*σ₉) :
    Motion.cheap G ℛ₇ ℛ₁ g₈ d₁ u₁ a₈ Z₀ ℛ₉ ∧
    Motion.cheap G ℛ₆ ℛ₁ g₈ (opposite d₁) u₁ a₈ Z₀ ℛ₉ ∧
    Motion.cheap G ℛ₅ ℛ₂ g₈ d₂ u₂ a₈ Z₀ ℛ₉ ∧
    Motion.cheap G ℛ₈ ℛ₂ g₈ (opposite d₂) u₂ a₈ Z₀ ℛ₉ := by
  refine ⟨channel_read w hx hf (hv (false,false)) (he _) hb hs hz ?_ (fun _ => rfl),
    channel_read w hx hf (hv (false,true)) (he _) hb hs hz ?_ (fun _ => rfl),
    channel_read w hx hf (hv (true,false)) (he _) hb hs hz ?_ (fun _ => rfl),
    channel_read w hx hf (hv (true,true)) (he _) hb hs hz ?_ (fun _ => rfl)⟩
  all_goals intro j; simp [NetPlan.select,centered,reflected]
  all_goals abel

end AH.Census.Group
