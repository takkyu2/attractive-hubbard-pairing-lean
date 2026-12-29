module

public import Pairing.PickBoth
public import Pairing.PatrolRush
public import Pairing.ClockSpot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A forbidden motion read from any of the three views -/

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

variable {p : Word V I → Prop} {q : Word W I → Prop} {a₈ b₈ : ℝ}

variable {m₈ : ℕ} {D₈ : ℝ}
local notation "δ₈" => (fun b => Bin.first (D (w.first b)))
local notation "δ₉" => (fun b => Bin.first (D (w.second b)))
local notation "λ₈" => (stableTrip m₈ α₀ δ₈ u₁ (I := I))
local notation "λ₉" => (stableTrip m₈ α₀ δ₉ u₂ (I := I))
local notation "η₈" => (rushRate I m₈ α₀)
local notation "η₉" => (φ₇ (fun m n => ¬(λ₈ m ∧ λ₉ n)))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : (MidClock w.before D z₀ ∨ MidClock w D z₀ ∨ MidClock w.afterView D z₀))
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
include z s hm he h₀ hs hL hl ha hc

omit [Fintype ι] in
set_option maxHeartbeats 1400000 in
theorem Survey.rush (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r) (hcost : p₉*π₀ ≤ π)
    (hb : Broad I m₈ α₀ D₈) (hm' : 62 ≤ (m₈:ℝ)) (hw : α₀ ≤ σ)
    (h₁ : π₁ ≤ 4*α₀^2) (h₂ : π₂ ≤ 4*α₀^2) :
    j₄ η₉ (Heat.bias σ) r 𝓢 (π*rushFee I m₈ α₀) := by
  have ht := z.positive_time
  have hn (x : B) : 0 ≤ v₀ x := by unfold Heat.ticks duration dt; positivity
  have hh (x : B) : v₀ x ≤ 1 := by
    have hd : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast z.hI
    exact (le_mul_of_one_le_left (hn x) (by linarith only [hd] :
      1 ≤ 2*(Fintype.card I:ℝ))).trans (hl x)
  have h₃ := Passage.rank_first z.band
  have hf : Function.Injective δ₈ :=
    fun _ _ he => Sum.inl.inj (Sum.inl.inj (w.injective (h₃ he)))
  have hg : Function.Injective δ₉ :=
    fun _ _ he => Sum.inr.inj (Sum.inl.inj (w.injective (h₃ he)))
  have hx : π₁+π₂ ≤ 8*σ^2 := by
    linarith only [h₁,h₂,pow_le_pow_left₀ hb.window.positive.le hw 2]
  exact z.exceptional_at w s hm he h₀ hs hL hl ha hc hy hr hcost hx
    (a₈ := η₈) (b₈ := η₈)
    (missed_motion (u := u₁) hb hm' (fun _ => hn _) (fun _ => hh _) h₁ hf)
    (missed_motion (u := u₂) hb hm' (fun _ => hn _) (fun _ => hh _) h₂ hg)

end AH.Census.Group
