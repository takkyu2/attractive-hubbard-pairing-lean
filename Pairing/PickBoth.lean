module

public import Pairing.PickRejoin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A two-part exception in each of the three readings -/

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
local notation "φ₇" => flagged w e δ F c S D L a₁ a₂ z₀ Y₂
local notation "π₀" => (Heat.price I (∑ j, v₀ (w.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.second j)) (Heat.bias σ))
local notation "u₁" => (v₀ ∘ w.first)
local notation "u₂" => (v₀ ∘ w.second)
local notation "j₄" => Collection.Witness δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E

variable {d : V → ℕ} {d' : W → ℕ} {α₀ b : ℝ}
local notation "π₁" => (∑ j, v₀ (w.first j))
local notation "π₂" => (∑ j, v₀ (w.second j))
local notation "π₃" => (v₀ ∘ w.afterView.first)
local notation "π₄" => (v₀ ∘ w.afterView.second)
local notation "π₅" => (Heat.price I (∑ j, v₀ (w.afterView.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.afterView.second j)) (Heat.bias σ))

variable {p : Word V I → Prop} {q : Word W I → Prop} {a₈ b₈ : ℝ}
local notation "π₇" => (Heat.price I (∑ j, v₀ (w.before.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.before.second j)) (Heat.bias σ))
local notation "π₈" => (v₀ ∘ w.before.first)
local notation "π₉" => (v₀ ∘ w.before.second)
local notation "ρ₁" => (fun m : Word (V ⊕ W) I => p (m ∘ Sum.inl) ∧ q (m ∘ Sum.inr))
local notation "ρ₂" => (φ₇ (fun m n => ¬(p m ∧ q n)))
local notation "ρ₅" => (Motion.restricted (I := I) (fun _ => 1))
local notation "ρ₆" => (π * (Real.sqrt (a₈+b₈) * Real.exp (8*(Fintype.card I:ℝ))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : (MidClock w.before D z₀ ∨ MidClock w D z₀ ∨ MidClock w.afterView D z₀))
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
include z s hm he h₀ hs hL hl ha hc

omit [Fintype ι] in
set_option maxHeartbeats 1200000 in
theorem Survey.exceptional_at (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r) (hcost : p₉*π₀ ≤ π)
    (htime : π₁+π₂ ≤ 8*σ^2)
    (hp : ρ₅ u₁ (fun m => ¬p m) ≤ a₈)
    (hq : ρ₅ u₂ (fun n => ¬q n) ≤ b₈) :
    j₄ ρ₂ (Heat.bias σ) r 𝓢 ρ₆ := by
  have ht := z.positive_time
  have hn (x : B) : 0 ≤ v₀ x := by unfold Heat.ticks duration dt; positivity
  rcases hm with hm|hm|hm
  · have h₁ : ρ₅ π₈ (fun _ => ¬True) ≤ 0 := by simp [Motion.restricted]
    have h₂ : ρ₅ π₉ (fun m => ¬ρ₁ m) ≤ a₈+b₈ :=
      split_failure (v := π₉) (fun _ => hn _) hp hq
    have hx : (∑ j, v₀ (w.before.first j)) + (∑ j, v₀ (w.before.second j)) ≤ 8*σ^2 := by
      rw [front_time,sum_of_isEmpty,zero_add]; exact htime
    have hc' : p₉*π₇ ≤ π := by rw [front_price]; exact hcost
    have hu := z.exceptional w.before s hm he h₀ hs hL hl ha hc hy hr hc' hx
      (p := fun _ => True) (q := ρ₁) h₁ h₂
    rw [rejoin_front,zero_add] at hu
    exact hu
  · exact z.exceptional w s hm he h₀ hs hL hl ha hc hy hr hcost htime hp hq
  have h₁ : ρ₅ π₃ (fun m => ¬ρ₁ m) ≤ a₈+b₈ :=
    split_failure (v := π₃) (fun _ => hn _) hp hq
  have h₂ : ρ₅ π₄ (fun _ => ¬True) ≤ 0 := by simp [Motion.restricted]
  have hx : (∑ j, v₀ (w.afterView.first j)) + (∑ j, v₀ (w.afterView.second j)) ≤ 8*σ^2 := by
    rw [rear_sum]
    simp only [sum_of_isEmpty,add_zero]
    exact htime
  have hc' : p₉*π₅ ≤ π := by rw [rear_price]; exact hcost
  have hu := z.exceptional w.afterView s hm he h₀ hs hL hl ha hc hy hr hc' hx
    (p := ρ₁) (q := fun _ => True) h₁ h₂
  rw [rejoin_rear,add_zero] at hu
  exact hu

end AH.Census.Group
