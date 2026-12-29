module

public import Pairing.HiveSignal
public import Pairing.RoundSum
public import Pairing.RoundPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A concrete three-dimensional contact test with total cost proportional to time -/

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
  {p : I → ℝ} {T₁ r a₀ J₀ : ℝ} {n₀ : ℕ}
local notation "Π₀" => (Heat.price I (∑ j, v₀ (w.first j)) (Heat.bias σ) *
    Heat.price I (∑ j, v₀ (w.second j)) (Heat.bias σ))
local notation "P₀" => perSeed I H η R Y ν Δ σ r

local notation "𝒳" => (fun x m n => listed G d u a₀ J₀ p (x+shift m n) (path m n))
variable (ρ : X ≃ X)
local notation "φ₀" => charges w e δ F c S D L a₁ a₂ z₀ Y₂ (𝒳 ∘ ρ)

omit [Fintype ι] in
set_option maxHeartbeats 550000 in
theorem Survey.cubic_visits (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r) (hγ : 0 ≤ γ)
    (h₃ : Fintype.card I = 3) (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (hw : samples path (v₀ ∘ w.first) (v₀ ∘ w.second) u)
    (hn : ∑ b, u b < (n₀:ℝ)) (hJ : 0 ≤ J₀) (ht : 1 ≤ a₀)
    (hx : γ * rootCost I a₀ J₀ ≤ 1)
    (hcost : 4 * P₀ * scaleCost I * ((n₀ + debit I (∑ b, u b))*Π₀) ≤ T₁) :
    Collection.Touch δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E φ₀
      (Heat.bias σ) r γ T₁ 𝓢 := by
  have ht₀ := z.positive_time
  have ht' (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have hs₀ : 0 < σ := zero_lt_one.trans_le hs
  have hq : 0 ≤ Heat.bias σ := by unfold Heat.bias; positivity
  have hq' : Heat.bias σ ≤ 1 := by
    unfold Heat.bias
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs]
  refine z.touch w (ρ := ρ) (f := 𝒳) (p' := p) s hm he h₀ hs hL hl ha hc
    (fun _ _ _ => listed_nn G)
    (fun b => max a₀ (timed d u b)) (fun b m n => visitFee d u a₀ (path m n) b)
    (fun b m n => shift m n + walked δ (before d (d b)) (path m n))
    hy hr hγ (fun _ _ _ => visitFee_nn _) (fun _ => ht.trans (le_max_left ..))
    (fun _ _ _ => (mul_le_mul_of_nonneg_left (listed_cap G h₃ hd hu hn ht hJ) hγ).trans hx)
    (fun _ _ _ => listed_signal G path shift _ _ _) ?_
  have hP : 0 ≤ P₀ := perSeed_nn I _ _ _ _ _ _ _ hr
  apply le_trans _ hcost
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hP) (scaleCost_pos _).le)
  exact sample_total G path hq hq' (fun _ => ht' _) (fun _ => ht' _) (fun _ => hl _) (fun _ => hl _)
    hw hd hu hn a₀

end AH.Census.Group
