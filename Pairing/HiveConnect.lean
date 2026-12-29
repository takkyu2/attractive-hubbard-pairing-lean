module

public import Pairing.HiveRead

/-! # A local factorial account on all prepared records -/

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
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "φ₀" => charges w e δ F c S D L a₁ a₂ z₀ Y₂ f
local notation "𝒲" => weighted G (v₀ ∘ w.first) (v₀ ∘ w.second) (Heat.bias σ)
local notation "𝓡" => perSeed I H η R Y ν Δ σ 1
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*Fintype.card ι*Δ + walkError (Fintype.card I) (Fintype.card ι) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓛" => (fun (o : ι → X) (x : ι → X) (s : Scripts ι B I) => ∏ j, seeded w δ (x j) (o j) (f (o j)) (s j))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
    (hp : ∀ x m n, 0 ≤ f x m n)
include z s hm he h₀ hs hL hl ha hc hp

set_option maxHeartbeats 700000 in
theorem Survey.invoice (o : ι ↪ X) (ho : ∀ j, o j ∈ Y₂)
    (hv : Collection.slack a₁ a₂ (Fintype.card X) z₁ z₂) :
    ∃ g : (ι → X) → (ι → X) → Record X (side n) → ℝ,
      (∀ x y, Collection.Paid δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ z₁ z₂ x y (g x y)
        ((𝓢 * ∏ j, 𝓡 * 𝒲 (f (o j))) * Collection.ratio (fun j => cloud G (Heat.bias σ) (o j)) x *
          Collection.ratio (fun j => cloud G (Heat.bias σ) (o j)) y)) ∧
      ∀ T ∈ E, (0 ≤ ∏ j, φ₀ (o j) T) ∧ (∏ j, φ₀ (o j) T) ≤ Collection.endpoints g T := by
  have hP (x : ι → X) (u : Scripts ι B I) : 0 ≤ 𝓛 o x u :=
    prod_nonneg fun j _ => seeded_nn w _ _ (hp _) _
  refine ⟨fun x y => tested D (𝓛 o x) (𝓔 x y),?_,fun T hT => ?_⟩
  · intro x y
    refine z.paid_full (α₁ := α₁) (α₂ := α₂) he (s.left.le.trans s.right) (𝓛 o x) (hP x)
      (fun _ => ⟨tested_nn (hP _),le_rfl⟩) ?_
    exact Survey.cloud_price w (G := G) (Z' := Z') (o := o) (x := x) (y := y)
      z hs hL hl ha hc hp
  exact z.read_list w s hm (h₀ _ hT) hv hp o ho

omit [Fintype ι] in
theorem Survey.factorial_local (hy : Y₁ ⊆ Y₂) :
    Collection.Factorial δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ E φ₀
      (Heat.bias σ) 𝓢 (fun x => 𝓡 * 𝒲 (f x)) := by
  intro U₁ hu v w' hv
  let o := Function.Embedding.subtype (· ∈ U₁)
  obtain ⟨g,hg,he'⟩ := z.invoice w s hm he h₀ hs hL hl ha hc hp o (fun j => hy (hu j.property)) hv
  have eq (p : X → ℝ) : (∏ j, p (o j)) = ∏ x ∈ U₁, p x := prod_attach U₁ p
  refine ⟨g,fun x y => ?_,fun T hT => ?_⟩
  · rw [← eq (fun x => 𝓡 * 𝒲 (f x))]
    exact hg x y
  rw [← eq (fun x => φ₀ x T)]
  exact he' T hT

end AH.Census.Group
