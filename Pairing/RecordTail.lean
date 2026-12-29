module

public import Pairing.FundAll
public import Pairing.RecordList
public import Pairing.ExcessLive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exponential tail for the observed contact cost in a prepared scan -/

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
local notation "Ω₁" => Record X (side n)
local notation "g₀" => (fun x a b => gainTest γ (f x a b))

omit [Fintype W] [Fintype Q] [Fintype I] [Fintype B] [Fintype X] in
theorem seeded_gain (δ : I → X) (x o : X) (test : Word V I → Word W I → ℝ)
    (b : Word B I) (γ : ℝ) {v : ℝ} (he : seeded w δ x o test b = v) :
    seeded w δ x o (fun m n => gainTest γ (test m n)) b = gainTest γ v := by
  rw [← he]
  unfold seeded
  split
  · rfl
  simp [gainTest]

set_option maxHeartbeats 260000 in
theorem Survey.excess (z : 𝒴)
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
          ∀ j, seeded w δ (x j) (o j) (f (o j)) (b.1 j) = φ (o j) T) :
    ∑ T ∈ E', W₁ T ≤ 𝒞 * Real.exp ((∑ x ∈ Y₁, 𝓡 * 𝒲 (g₀ x)) - γ*T₁) := by
  have hw (T : Ω₁) : 0 ≤ W₁ T := mul_nonneg (z.hpos T) (sq_nonneg _)
  have hZ := Z_pos δ t U μ β
  have ht := z.positive_time
  have ht' (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have hC : 0 ≤ 𝒞 := perScan_nn _ _ _ _ _ _ _ _ _ z.hη.le hZ.le
  have hg (x m n) : 0 ≤ g₀ x m n := gain_nonneg hγ (hp _ _ _)
  have hh (x) : 0 ≤ 𝓡 * 𝒲 (g₀ x) :=
    mul_nonneg (perSeed_nn I _ _ _ _ _ _ _ hr)
      (weighted_nn G (fun _ => ht' _) (fun _ => ht' _) _ (hg x))
  refine Excess.list_tail (Ω := Record X (side n)) (X := X) (W := W₁)
    (D := E) (E := E') (f := φ) (p := fun x => 𝓡 * 𝒲 (g₀ x))
    (t := T₁) (U := Y₁) hw hE hC hγ hh ?_ h₁
  intro k o ho ho'
  obtain ⟨hcap,u,z₁,z₂,hu,hz,hv'⟩ := hv k o ho ho'
  refine Survey.listed w (o := o) (φ := Excess.factor γ φ) (f := g₀) (E := E) z (c := c) (Z := Z) (Z' := Z') (α₁ := α₁) (α₂ := α₂)
    (hf k o hcap) hu hz hr hs hL hl ha hc hg ?_
  intro T hT hφ
  have hn (j) : φ (o j) T ≠ 0 := by
    intro h'
    apply hφ j
    unfold Excess.factor gainTest
    rw [h',mul_zero,Real.exp_zero,sub_self]
  obtain ⟨x,y,b,hb,hb'⟩ := hv' T hT hn
  refine ⟨x,y,b,hb,fun j => ?_⟩
  exact seeded_gain w δ (x j) (o j) (f (o j)) (b.1 j) γ (hb' j)

end AH.Census.Group
