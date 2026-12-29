module

public import Pairing.NetChannel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Admissibility of the four readings for the same electronic survey -/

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
local notation "u₁" => (v₀ ∘ w.first)
local notation "u₂" => (v₀ ∘ w.second)
local notation "d₁" => (fun b => Bin.first (D (w.first b)))
local notation "d₂" => (fun b => Bin.first (D (w.second b)))
local notation "Ξ₇" => (NetPlan.select δ d₁ d₂ u₁ u₂ anchor)
local notation "M₁" => (∑ j, v₀ (w.first j))
local notation "M₂" => (∑ j, v₀ (w.second j))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
include z

omit [Fintype ι] [Nonempty J] [Fintype P] [Fintype Q] in
theorem Survey.channels (hl : ∀ b, 2*(Fintype.card I:ℝ)*v₀ b ≤ 1)
    (hσ : 1 ≤ σ₉) (h₁ : 2*σ₉^2 ≤ M₁) (h₂ : M₁ ≤ 4*σ₉^2)
    (h₃ : 2*σ₉^2 ≤ M₂) (h₄ : M₂ ≤ 4*σ₉^2)
    (l : Bool × Bool) :
    (Ξ₇ l).Valid u₁ u₂ σ₉ := by
  have ht := z.positive_time
  have hn (x : B) : 0 ≤ v₀ x := by unfold Heat.ticks duration dt; positivity
  have hh (x : B) : v₀ x ≤ 1 := by
    have hd : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast z.hI
    exact (le_mul_of_one_le_left (hn x) (by linarith only [hd] :
      1 ≤ 2*(Fintype.card I:ℝ))).trans (hl x)
  have h₅ := Passage.rank_first z.band
  have hf : Function.Injective d₁ :=
    fun _ _ he => Sum.inl.inj (Sum.inl.inj (w.injective (h₅ he)))
  have hg : Function.Injective d₂ :=
    fun _ _ he => Sum.inr.inj (Sum.inl.inj (w.injective (h₅ he)))
  have hp : 0 < 2*σ₉^2 := by positivity
  exact NetPlan.valid hf hg (u := u₁) (v := u₂) (fun _ => hn _) (fun _ => hn _)
    (fun _ => hh _) (fun _ => hh _) (hp.trans_le h₁) (hp.trans_le h₃) h₂ h₄ l

end AH.Census.Group
