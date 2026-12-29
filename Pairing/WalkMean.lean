module

public import Pairing.WalkCapture
import Mathlib.Tactic.Positivity

/-! # Sum the electronic weights with any nonnegative test of the coarse paths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon Wick.Clock.ArrayCore

variable {n l' m' : ℕ} {X I J C B ι : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype ι]
variable [Nonempty J]

variable {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {T : Record X (side n)} {D : B → Bin n} {K L h : ℕ} {t U μ β η : ℝ} {o : Program ι I D}
local notation "𝒜" => display e I F c S D T L

variable {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (duration S τ₀)
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}

variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}

local notation "f₀" => (fun j => (t₁ (z₂ j), y j))
local notation "f₁" => (fun j => (t₁ (z₁ j), x j))

local notation "𝒞" => walkCharge e δ S D t U β h x
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

local notation "𝒜₁" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y
local notation "𝒳" => sweptProgram e δ D a₁ a₂ x
local notation "𝒲" => Scripts ι B I

def bridgeSum (D : B → Bin n) (δ : I → X) (τ : ℝ) (x y : ι → X) (P : Scripts ι B I → ℝ) :=
  ∑ s, (if ∀ j, afterAll δ (x j) (s j) = y j then P s else 0) * fleet D τ s

def earnings (δ : I → X) (t U μ β : ℝ) (i : I) (D : B → Bin n)
    (P : Scripts ι B I → ℝ) (good : Program ι I D → Record X (side n) → Prop) :=
  ∑ T, (∑ o, if good o T then P o.1 else 0) * original δ t U μ β i T

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
include z

omit [Nonempty J] [Fintype ι] in
theorem Survey.positive_time : 0 ≤ τ₀ := by
  have := z.ht
  have := z.hβ
  have := z.hU
  unfold scale
  positivity

omit [Nonempty J] [Fintype ι] in
theorem Survey.surcharge (r : ℕ) (E : ℝ) :
    0 ≤ (1+6*η)^K * Real.exp (ν*r*Δ+E) := by
  have := z.hη
  positivity

set_option maxHeartbeats 800000 in
theorem Survey.mean (P : 𝒲 → ℝ) (hp : ∀ s, 0 ≤ P s) :
    earnings δ t U μ β i D P 𝒜₁ ≤
      (κ₁ * bridgeSum D δ τ₀ x y P) *
        ∑ T : Record X (side n), forced δ t U μ β i f₀ f₁ T := by
  let A : 𝒲 → ℝ := fun s => if ∀ j, afterAll δ (x j) (s j) = y j then P s else 0
  have hA (s) : 0 ≤ A s := by unfold A; split; exact hp s; exact le_rfl
  have hk : 0 ≤ κ₁ := z.surcharge _ _
  refine reindex_price 𝒳 (fun o T => κ₁ * (A o.1 * 𝒞 o T)) _ z.hpos ?_ ?_
  · intro o T
    rw [← charge_clock z.band.fill.1 (toggle_clock (𝒳 o) T)]
    split
    · rename_i h₀
      have he : A o.1 = P o.1 := ite_eq_left (z.ends h₀)
      rw [he,mul_left_comm κ₁,mul_assoc]
      exact mul_le_mul_of_nonneg_left (z.test_price h₀) (hp _)
    rw [zero_mul]
    exact mul_nonneg (mul_nonneg hk (mul_nonneg (hA _) (charge_nn z.positive_time)))
      (forced_nn (z.hpos _))
  intro T
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (charge_sum z.positive_time A hA) hk

end AH.Census.Group
