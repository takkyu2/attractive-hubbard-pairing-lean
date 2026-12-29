module

public import Pairing.NetTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Reading a net of trajectory tests on one electronic record -/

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
local notation "Y" => dilate t U
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

variable {O : Type} [Fintype O] {d : O → ℕ} {u : O → ℝ}
  (path : Word V I → Word W I → Word O I) (shift : Word V I → Word W I → X)
  {p : I → ℝ} {T₁ r a₀ : ℝ}

variable {A : Gauge} {k l : ℕ} (ρ : X ≃ X)
local notation "N₀" => (Nodes I k × Nodes I k)
local notation "Θ" => ∑ b, u b
local notation "𝒯" => charges w e δ F c S D L a₁ a₂ z₀ Y₂
local notation "D₁" => Fintype.card I
local notation "C₀" => ite (D₁ = 2) Θ ((A.n:ℝ)+debit I Θ)

def nodeFee (G : Spectral.Grid δ (side l')) (A : Gauge) (d : O → ℕ) (u : O → ℝ)
    (a₀ : ℝ) (l : ℕ) (j : Nodes I k × Nodes I k) :=
  let π := Motion.speed (approx l j.2) (∑ b, u b)
  let y := Motion.project G (approx l j.1)
  (fun x m n => Motion.ticket G A d u a₀ π (x+(shift m n+y)) (path m n)) ∘ ρ

local notation "𝓝" => (fun j : N₀ => 𝒯 (nodeFee path shift ρ G A d u a₀ l j))

variable {ι' : Type} [Fintype ι'] {x₀ : ι' ↪ X} {o₀ : ι' → X} {v : ι' → Word O I}
local notation "ℛ" => readWord e δ F c S D T L a₁ a₂ z₀
local notation "ℛ₁" => (fun j => ℛ (x₀ j) ∘ w.first)
local notation "ℛ₂" => (fun j => ℛ (x₀ j) ∘ w.second)

omit [Fintype ι] [Fintype V] [Fintype W] [Fintype P] [Fintype Q] [Fintype B]
  [Nonempty J] [Fintype J] in
theorem net_read (hu : ∀ b, 0 ≤ u b)
    (hx : ∀ j, x₀ j ∈ Y₁)
    (hf : ∀ j, confined e I F c S D L a₁ a₂ z₀ Y₂ (x₀ j) T)
    (ho : ∀ j, o₀ j = ρ (x₀ j) + shift (ℛ₁ j) (ℛ₂ j))
    (hv : ∀ j, v j = path (ℛ₁ j) (ℛ₂ j))
    (he : ∀ j, ∑ x ∈ Y₁, 𝓝 j x T ≤ T₁) :
    Motion.priced G o₀ v A d u a₀ k l T₁ := by
  intro j
  have h : univ.image x₀ ⊆ Y₁ := by
    intro x hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
    exact hx i
  apply le_trans _ (he j)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => ?_))
  · rw [sum_image x₀.injective.injOn]
    apply sum_le_sum
    intro i _
    rw [ho,hv]
    dsimp only [nodeFee,charges,Function.comp_apply]
    rw [ite_eq_left (hf i),add_assoc]
  dsimp only [charges]
  split
  · exact Motion.ticket_nn G hu
  exact le_rfl

end AH.Census.Group
