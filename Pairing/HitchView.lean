module

public import Pairing.HeatView
public import Pairing.HitchSolo
public import Pairing.PickMotion
public import Pairing.HitchTurn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A two-piece displacement test made at the arrival face -/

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
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable {π r : ℝ} {test : Word V I → Word W I → Prop}
local notation "p₉" => perSeed I H η R Y ν Δ σ r
local notation "π₀" => (Heat.price I (∑ j, v₀ (w.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.second j)) (Heat.bias σ))
local notation "j₄" => Collection.Witness δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E

variable {d : V → ℕ} {d' : W → ℕ} {α₀ b : ℝ}
local notation "φ₈" => flagged w.afterView e δ F c S D L a₁ a₂ z₀ Y₂
local notation "π₁" => (∑ j, v₀ (w.first j))
local notation "π₂" => (∑ j, v₀ (w.second j))
local notation "π₃" => (v₀ ∘ w.afterView.first)
local notation "π₄" => (v₀ ∘ w.afterView.second)
local notation "π₅" => (Heat.price I (∑ j, v₀ (w.afterView.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.afterView.second j)) (Heat.bias σ))
local notation "π₆" => (4*(Fintype.card I:ℝ)*Real.exp (8-b))
local notation "𝔯₀" => (fun m : Word (V ⊕ W) I => shortTrip d (b*α₀) (m ∘ Sum.inl) ∧ shortTrip d' (b*α₀) (m ∘ Sum.inr))

omit [Fintype I] [Fintype X] [AddCommGroup X] [Fintype ι] [Fintype B] [Fintype P] [Fintype Q] in
theorem rear_sum : (∑ j, v₀ (w.afterView.first j)) = π₁ + π₂ := by
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype X] [AddCommGroup X] [Fintype ι] [Fintype B] [Fintype P] [Fintype Q] in
theorem rear_price : π₅ = π₀ := by
  rw [rear_sum]
  simp only [Heat.price,sum_of_isEmpty,zero_mul,Real.exp_zero,mul_one,add_mul,Real.exp_add]
  ring
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w.afterView D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
include z s hm he h₀ hs hL hl ha hc

omit [Fintype ι] in
set_option maxHeartbeats 650000 in
theorem Survey.travel (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r)
    (hcost : p₉ * π₀ ≤ π) (hf : 1 ≤ α₀) (hw : α₀ ≤ σ)
    (h₁ : π₁ ≤ 4*α₀^2) (h₂ : π₂ ≤ 4*α₀^2) :
    j₄ (φ₈ (fun m _ => ¬(𝔯₀ m ∧ True))) (Heat.bias σ) r 𝓢 (π*fare I b) := by
  have ht := z.positive_time
  have hn (x : B) : 0 ≤ v₀ x := by unfold Heat.ticks duration dt; positivity
  have hp : Motion.restricted (fun _ => 1) π₃ (fun m => ¬𝔯₀ m) ≤ π₆ :=
    long_trip (v := π₃) (I := I) (fun x => hn (w.afterView.first x)) hf h₁ h₂ d d' b
  have hq : Motion.restricted (I := I) (fun _ => 1) π₄ (fun _ => ¬True) ≤ 0 := by
    simp [Motion.restricted]
  have htime : (∑ j, v₀ (w.afterView.first j))+(∑ j, v₀ (w.afterView.second j)) ≤ 8*σ^2 := by
    rw [rear_sum]
    simp only [sum_of_isEmpty,add_zero]
    linarith only [h₁,h₂,pow_le_pow_left₀ (by positivity) hw 2]
  have hcost' : p₉*π₅ ≤ π := by rw [rear_price]; exact hcost
  have hh := z.exceptional w.afterView s hm he h₀ hs hL hl ha hc hy hr hcost' htime
    (A := π₆) (A' := 0) (p := 𝔯₀) (q := fun _ => True) hp hq
  rw [add_zero] at hh
  exact hh

end AH.Census.Group
