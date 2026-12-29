module

public import Pairing.RecordTail
public import Pairing.ShadeJump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact concentration with variable observation charges on an electronic band -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {p : Fin l → X → ℝ} {u : ℕ}
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z'
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ q γ : ℝ}
    {E E' : Finset (Record X (side n))}
    {φ : X → Record X (side n) → ℝ}
    {f : X → Word V I → Word W I → ℝ}
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "W₁" => original δ t U μ β i
local notation "𝒵" => AH.Z δ t U μ β
local notation "𝒞" => perScan (Fintype.card I) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y
    (dt (side n)*(β*U/2)) 𝒵
local notation "𝓡" => perSeed I H η R Y ν Δ σ r
local notation "𝒲" => weighted G (v₀ ∘ w.first) (v₀ ∘ w.second) (bias σ)
local notation "𝒴" => Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b'

variable {m : ℕ} [NeZero m] {Y₁ : Finset X} {T₁ : ℝ}
local notation "g₀" => (fun x a b => gainTest γ (f x a b))

variable {O : Type} [Fintype O] (τ : O → ℝ)
  (fee : O → Word V I → Word W I → ℝ)
  (loc : O → Word V I → Word W I → X) {p' : I → ℝ}

set_option maxHeartbeats 500000 in
theorem Survey.contact_bill (z : 𝒴)
    (hf : fundedLists G t U μ β i m (bias σ) r θ A (side n))
    (hr : 0 ≤ r) (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*v₀ b ≤ 1)
    (ha : σ^2 ≤ ∑ a, v₀ (w.early a)) (hc : σ^2 ≤ ∑ c, v₀ (w.late c))
    (hp : ∀ x m n, 0 ≤ f x m n)
    (hγ : 0 ≤ γ) (hE : E' ⊆ E) (h₁ : ∀ T ∈ E', T₁ ≤ ∑ x ∈ Y₁, φ x T)
    (hv : ∀ (k : ℕ) (o : Fin k ↪ X), (∀ j, o j ∈ Y₁) → Excess.live E φ o →
      localCap G o m A ∧ ∃ (u : ℕ) (z₁ z₂ : Fin k → Fin (side n)),
        u ≤ long k 0 θ (side n) ∧ faceSlots u (short θ (side n)) z₁ z₂ ∧
        ∀ T ∈ E, (∀ j, φ (o j) T ≠ 0) → ∃ x y b, 𝓔 z₁ z₂ x y b T ∧
          ∀ j, seeded w δ (x j) (o j) (f (o j)) (b.1 j) = φ (o j) T)
    (hw : ∀ i m n, 0 ≤ fee i m n) (ht : ∀ i, 1 ≤ τ i)
    (hx : ∀ x m n, γ*f x m n ≤ 1)
    (hb : ∀ x m n, f x m n ≤ signal G τ fee loc p' x m n)
    (hcost : 4 * 𝓡 * scaleCost I * ∑ j, 𝒲 (fee j) ≤ T₁) :
    ∑ T ∈ E', W₁ T ≤ 𝒞 * Real.exp (-(γ*T₁/2)) := by
  have hZ := Z_pos δ t U μ β
  have hC : 0 ≤ 𝒞 := perScan_nn _ _ _ _ _ _ _ _ _ z.hη.le hZ.le
  have hR : 0 ≤ 𝓡 := perSeed_nn I _ _ _ _ _ _ _ hr
  have hτ := z.positive_time
  have ht' (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have he (x) : 0 ≤ 𝒲 (g₀ x) := weighted_nn G (fun _ => ht' _) (fun _ => ht' _) _
    (fun _ _ => gain_nonneg hγ (hp _ _ _))
  apply (Survey.excess w (φ := φ) (f := f) (E := E) (E' := E') (Y₁ := Y₁) z (c := c) (Z := Z) (Z' := Z') (α₁ := α₁) (α₂ := α₂)
    hf hr hs hL hl ha hc hp hγ hE h₁ hv).trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.exp_le_exp,← Finset.mul_sum]
  have hs₀ : ∑ x ∈ Y₁, 𝒲 (g₀ x) ≤ 2*γ*(scaleCost I * ∑ j, 𝒲 (fee j)) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => he _)).trans
      (graded_signal G τ fee loc (s := v₀ ∘ w.first) (l := v₀ ∘ w.second) (p := p') (f := f) (fun _ => ht' _) (fun _ => ht' _) hw ht hγ hp hx hb)
  linarith only [mul_le_mul_of_nonneg_left hs₀ hR,mul_le_mul_of_nonneg_left hcost hγ]

end AH.Census.Group
