module

public import Pairing.HiveConnect
public import Pairing.HiveSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Local price of simultaneous contact tests on occupied paths -/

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
variable (ρ : X ≃ X)
local notation "φ₀" => charges w e δ F c S D L a₁ a₂ z₀ Y₂ (f ∘ ρ)
local notation "g₀" => (fun x a b => gainTest γ (f x a b))
local notation "𝒲" => weighted G (v₀ ∘ w.first) (v₀ ∘ w.second) (Heat.bias σ)
local notation "𝓡" => perSeed I H η R Y ν Δ σ 1
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*Fintype.card ι*Δ + walkError (Fintype.card I) (Fintype.card ι) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
    (hp : ∀ x m n, 0 ≤ f x m n)
include z s hm he h₀ hs hL hl ha hc hp

variable {O : Type} [Fintype O] (τ : O → ℝ)
  (fee : O → Word V I → Word W I → ℝ)
  (loc : O → Word V I → Word W I → X) {p' : I → ℝ} {T₁ r : ℝ}

omit [Fintype ι] in
set_option maxHeartbeats 760000 in
theorem Survey.touch (hy : Y₁ ⊆ Y₂) (hr : 0 ≤ r) (hγ : 0 ≤ γ)
    (hw : ∀ i m n, 0 ≤ fee i m n) (ht : ∀ i, 1 ≤ τ i)
    (hx : ∀ x m n, γ*f x m n ≤ 1)
    (hb : ∀ x m n, f x m n ≤ signal G τ fee loc p' x m n)
    (hcost : 4 * perSeed I H η R Y ν Δ σ r * scaleCost I * ∑ j, 𝒲 (fee j) ≤ T₁) :
    Collection.Touch δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E φ₀
      (Heat.bias σ) r γ T₁ 𝓢 := by
  have ht₀ := z.positive_time
  have ht' (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have he₀ (x) : 0 ≤ 𝒲 (g₀ x) := weighted_nn G (fun _ => ht' _) (fun _ => ht' _) _
    (fun _ _ => gain_nonneg hγ (hp _ _ _))
  have hR : 0 ≤ 𝓡 := perSeed_nn I _ _ _ _ _ _ _ zero_le_one
  have hη := z.hη
  refine ⟨hγ,by positivity,?_,fun j => 𝓡 * 𝒲 (g₀ (ρ j)),
    fun j => mul_nonneg hR (he₀ (ρ j)),?_,?_⟩
  · intro T _ j _ hj
    have hn : φ₀ j T ≠ 0 := fun h => by apply hj; rw [h]; simp [gainTest]
    exact (charged w hn).1
  · have hs₀ : ∑ x ∈ Y₁, 𝒲 (g₀ (ρ x)) ≤ 2*γ*(scaleCost I * ∑ j, 𝒲 (fee j)) :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => he₀ (ρ x))).trans
        ((Equiv.sum_comp ρ (fun x => 𝒲 (g₀ x))).le.trans
        (graded_signal G τ fee loc (s := v₀ ∘ w.first) (l := v₀ ∘ w.second)
          (p := p') (f := f) (fun _ => ht' _) (fun _ => ht' _) hw ht hγ hp hx hb))
    have he' : perSeed I H η R Y ν Δ σ r = 𝓡 * r := by unfold perSeed; rw [mul_one]
    rw [he'] at hcost
    rw [← Finset.mul_sum,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hs₀ (mul_nonneg hr hR),mul_le_mul_of_nonneg_left hcost hγ]
  have hh : (fun j T => gainTest γ (φ₀ j T)) =
      charges w e δ F c S D L a₁ a₂ z₀ Y₂ (g₀ ∘ ρ) := by
    funext j T
    unfold charges
    dsimp only
    split
    · rfl
    simp [gainTest]
  rw [hh]
  exact z.factorial_local w s hm he h₀ hs hL hl ha hc
    (fun _ _ _ => gain_nonneg hγ (hp _ _ _)) hy

end AH.Census.Group
