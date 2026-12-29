module

public import Pairing.HiveBasis
public import Pairing.CrossWalk
public import Pairing.Tax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the scan cost and the cloud of each labelled seed -/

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
local notation "𝒴" => Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b'
local notation "𝒲" => weighted G (v₀ ∘ w.first) (v₀ ∘ w.second) (Heat.bias σ)
local notation "𝓡" => perSeed I H η R Y ν Δ σ 1
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*Fintype.card ι*Δ + walkError (Fintype.card I) (Fintype.card ι) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓛" => (fun (x : ι → X) (s : Scripts ι B I) => ∏ j, seeded w δ (x j) (o j) (f (o j)) (s j))

omit [Fintype J] [Nonempty J] [Fintype X] [AddCommGroup X] in
theorem per_list (b : ι → ℝ) :
    𝓗 * (∏ j, frontPrice I Δ σ * b j) = 𝓢 * ∏ j, 𝓡 * b j := by
  rw [split_error,Real.exp_add,Real.exp_nat_mul,prod_mul_distrib,prod_const,card_univ,
    prod_mul_distrib (f := fun _ : ι => 𝓡),prod_const,card_univ,perSeed,mul_one,mul_pow]
  ring

omit [Nonempty J] in
theorem Survey.cloud_price (z : 𝒴)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*v₀ b ≤ 1)
    (ha : σ^2 ≤ ∑ a, v₀ (w.early a)) (hc : σ^2 ≤ ∑ c, v₀ (w.late c))
    (hp : ∀ x m n, 0 ≤ f x m n)  :
    𝓗 * bridgeSum D δ τ₀ x y (𝓛 x) ≤
      (𝓢 * ∏ j, 𝓡 * 𝒲 (f (o j))) * Collection.ratio (fun j => cloud G (Heat.bias σ) (o j)) x *
        Collection.ratio (fun j => cloud G (Heat.bias σ) (o j)) y := by
  have hs' : 0 < σ := zero_lt_one.trans_le hs
  have hq : 0 < Heat.bias σ := by unfold Heat.bias; positivity
  have hq' : 2*Heat.bias σ ≤ 1 := by
    unfold Heat.bias
    field_simp
    linarith only [hs]
  have ht := z.positive_time
  have ht' (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have hd : ∑ b, v₀ b = Δ := z.band.fill.duration _
  rw [← per_list,bridge_product,Collection.ratio,Collection.ratio,mul_assoc 𝓗,mul_assoc 𝓗,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => bridge_nn ht (seeded_nn w _ _ (hp _))) ?_) (z.surcharge _ _)
  intro j _
  rw [seed_ends]
  apply (linear_smoothed w G hq hq' ht' hl hs' hL ha hc _ _ _ (hp _)).trans
  have hc₁ := linear_diffusive w G ht' hs' (hp (o j))
  rw [hd] at hc₁
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc₁ (cloud_pos G hq _ _).le) (cloud_pos G hq _ _).le

end AH.Census.Group
