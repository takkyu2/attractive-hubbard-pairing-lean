module

public import Pairing.TimeAccount
public import Pairing.CrossDebit
public import Pairing.BridgeWord
import Mathlib.Tactic.Positivity

/-! # Local walk costs for both kinds of payment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒜" => display e I F c S D T L

variable [Fintype B] {A : Finset B} {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (partTime D A τ₀)
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable [Nonempty J] {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}

variable {R₀ : ℝ} {V : Finset X} {o : Program ι I D}
local notation "𝒜₁" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y
local notation "𝒳" => sweptProgram e δ D a₁ a₂ x
local notation "𝒲" => Scripts ι B I
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b')

def tested (D : B → Bin n) (P : Scripts ι B I → ℝ)
    (good : Program ι I D → Record X (side n) → Prop)
    (T : Record X (side n)) := ∑ o, programScore D P good o T

variable (he : ∀ j, F j = c → e j ∈ V)
    (cov : coversTime D A a₁ a₂) (ha₀ : a₁ ≤ a₂)
    (hR : 0 ≤ R) (hm : partTime D A (β*scale t U) ≤ ((a₂.val:ℝ)-a₁.val-L) *
      (dt (side n)*(β*scale t U)) + R)
include z he cov ha₀ hR hm

variable {g : Record X (side n) → ℝ}

theorem Survey.paid (P : 𝒲 → ℝ) (hp : ∀ s, 0 ≤ P s)
    (hg : ∀ T, 0 ≤ g T ∧ g T ≤ tested D P 𝒜₁ T) {q : ℝ}
    (hq : κ₁ * bridgeSum (partialBins D A) δ τ₀ x y P ≤ q) :
    Collection.Paid δ t U μ β H i G M K L a k' Z₁ S Z Z' V z₁ z₂ x y g q := by
  have hu := z.account (Z := Z) (Z' := Z') (i := i) (G := G)
    (α₁ := α₁) (α₂ := α₂) (x := x) (y := y) (z₁ := z₁) (z₂ := z₂)
    he cov ha₀ hR hm P hp
  exact ⟨Program ι I D,inferInstance,𝒳,_,_,
    ⟨hu.cost,hu.nn,hu.clock,fun T => (hu.total T).trans hq,hu.edit⟩,hg⟩

omit cov hR hm in
theorem Survey.paid_full (P : 𝒲 → ℝ) (hp : ∀ s, 0 ≤ P s)
    (hg : ∀ T, 0 ≤ g T ∧ g T ≤ tested D P 𝒜₁ T) {q : ℝ}
    (hq : (1+6*η)^K * Real.exp (ν*k₀*duration S τ₀ +
      walkError d₀ k₀ M K Z'.card H η R₀ (L*b₀) Y (dt (side n)*(β*U/2))) *
      bridgeSum D δ τ₀ x y P ≤ q) :
    Collection.Paid δ t U μ β H i G M K L a k' Z₁ S Z Z' V z₁ z₂ x y g q := by
  refine z.paid he (A := univ) (fun _ _ _ _ _ => mem_univ _) ha₀ z.hR ?_ P hp hg ?_
  · rw [partTime.full z.band.fill]
    exact z.hm
  rw [partTime.full z.band.fill,partialBins.full]
  exact hq

end AH.Census.Group
