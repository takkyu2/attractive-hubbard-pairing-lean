module

public import Pairing.CrossWalk
public import Pairing.FarWord
public import Pairing.RecordPaid
import Mathlib.Tactic.Positivity

/-! # One cut with a nonnegative word test -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Spectral Sweep.Beacon Heat Heat.Motion

variable {n l' m' : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : Unit → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V : Finset X} {A : Finset B} {R₀ q r C₀ : ℝ} {b d : B}
    {σ θ γ : ℝ} {x y : Unit → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {o : Unit → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Y" => dilate t U
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*partTime D A τ₀ +
      walkError (Fintype.card I) 1 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓟" => Collection.Paid δ t U μ β H i G M K L a k' Z₁ S Z Z' V z₁ z₂ x y

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b') (he : ∀ j, F j = c → e j ∈ V)
    (cov : coversTime D A a₁ a₂) (ha₀ : a₁ ≤ a₂)
    (hR : 0 ≤ R) (hm : partTime D A (β*scale t U) ≤ ((a₂.val:ℝ)-a₁.val-L) *
      (dt (side n)*(β*scale t U)) + R)
include z he cov ha₀ hR hm

set_option maxHeartbeats 560000 in
theorem Survey.solo (P : Word B I → ℝ) (hp : ∀ s, 0 ≤ P s)
    (hq : 𝓗 * bridgeWord (partialBins D A) δ τ₀ (x ()) (y ()) P ≤ C₀) :
    ∃ g, 𝓟 g C₀ ∧ ∀ T, (∃ o, 𝓔 x y o T ∧ 1 ≤ P (o.1 ())) → 1 ≤ g T := by
  let f (s : Scripts Unit B I) := ∏ j : Unit, P (s j)
  have hf (s) : 0 ≤ f s := prod_nonneg fun _ _ => hp _
  let _ := programFintype Unit I D
  let g := tested D f (𝓔 x y)
  have hn (T : Record X (side n)) (o : Program Unit I D) :
      0 ≤ programScore D f (𝓔 x y) o T := by
    unfold programScore
    split
    · exact hf _
    exact le_rfl
  refine ⟨g,z.paid (Z := Z) (Z' := Z') (α₁ := α₁) (α₂ := α₂) (i := i) (G := G)
    (z₁ := z₁) (z₂ := z₂) (x := x) (y := y) he cov ha₀ hR hm f hf
    (fun T => ⟨sum_nonneg fun o _ => hn T o,le_rfl⟩) ?_,?_⟩
  · have eq := bridge_product (D := partialBins D A) (δ := δ) (τ := τ₀)
       (x := x) (y := y) (fun _ => P)
    unfold f
    rw [eq]
    simpa using hq
  rintro T ⟨o,ho,hp'⟩
  refine le_trans ?_ (single_le_sum (fun a _ => hn T a) (mem_univ o))
  rw [programScore,ite_eq_left ho]
  simpa [f] using hp'

end AH.Census.Group
