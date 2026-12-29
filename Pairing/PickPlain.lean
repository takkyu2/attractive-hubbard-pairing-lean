module

public import Pairing.PickTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Occupation price at an arbitrary internal face -/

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
    {f : X → Word V I → Word W I → ℝ} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*Fintype.card ι*Δ + walkError (Fintype.card I) (Fintype.card ι) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable {π r : ℝ} {test : Word V I → Word W I → Prop}
local notation "p₉" => perSeed I H η R Y ν Δ σ r
local notation "φ₅" => confined e I F c S D L a₁ a₂ z₀ Y₂
local notation "φ₇" => flagged w e δ F c S D L a₁ a₂ z₀ Y₂
local notation "π₀" => (Heat.price I (∑ j, v₀ (w.first j)) (Heat.bias σ) * Heat.price I (∑ j, v₀ (w.second j)) (Heat.bias σ))
local notation "u₁" => (v₀ ∘ w.first)
local notation "u₂" => (v₀ ∘ w.second)
local notation "j₄" => Collection.Witness δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
include z s hm he h₀ hs hL hl ha hc

omit [Fintype ι] in
theorem Survey.occupant (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r)
    (hcost : p₉ * π₀ ≤ π) :
    j₄ φ₅ (Heat.bias σ) r 𝓢 π := by
  have ht := z.positive_time
  have hn (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have hp := perSeed_nn I H η R Y ν Δ σ hr
  have hq : 0 ≤ Heat.bias σ := by unfold Heat.bias; positivity
  have hq' : Heat.bias σ ≤ 1 := by
    rw [Heat.bias,div_le_iff₀ (by positivity)]
    linarith
  have hEq : φ₅ = φ₇ (fun _ _ => True) := by
    funext x T; simp [flagged]
  rw [hEq]
  apply z.binary w s hm he h₀ hs hL hl ha hc hy
    ((mul_nonneg hp (mul_nonneg (Heat.price_pos ..).le (Heat.price_pos ..).le)).trans hcost)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) hcost
  simpa only [ite_true,one_mul,Function.comp_apply] using
    weighted_constant G (s := u₁) (l := u₂) hq hq' (fun _ => hn _) (fun _ => hn _)
      (fun _ => hl _) (fun _ => hl _) zero_le_one

end AH.Census.Group
