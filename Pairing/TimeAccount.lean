module

public import Pairing.TimeIssue
import Mathlib.Tactic.Positivity

/-! # The account for an arbitrary nonnegative walk observable -/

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
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable [Nonempty J] {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}

local notation "f₀" => (fun j => (t₁ (z₂ j), y j))
local notation "f₁" => (fun j => (t₁ (z₁ j), x j))

variable {R₀ : ℝ} {V : Finset X} {o : Program ι I D}
local notation "𝒜₁" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y
local notation "𝒳" => sweptProgram e δ D a₁ a₂ x
local notation "𝒲" => Scripts ι B I
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b')

def programScore (D : B → Bin n) (P : Scripts ι B I → ℝ)
    (good : Program ι I D → Record X (side n) → Prop)
    (o : Program ι I D) (T : Record X (side n)) := if good o T then P o.1 else 0

def fee (e : J ↪ X) (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n) (A : Finset B)
    (t U β : ℝ) (h : ℕ) (x y : ι → X) (C₀ : ℝ) (P : Scripts ι B I → ℝ)
    (o : Program ι I D) (T : Record X (side n)) :=
  C₀ * ((if ∀ j, afterAll δ (x j) (o.1 j) = y j then P o.1 else 0) *
    partCharge e δ S D A t U β h x o T)

variable (he : ∀ j, F j = c → e j ∈ V)
    (cov : coversTime D A a₁ a₂) (ha₀ : a₁ ≤ a₂)
    (hR : 0 ≤ R) (hm : partTime D A (β*scale t U) ≤ ((a₂.val:ℝ)-a₁.val-L) *
      (dt (side n)*(β*scale t U)) + R)
include z he cov ha₀ hR hm

set_option maxHeartbeats 750000 in
theorem Survey.account (P : 𝒲 → ℝ) (hp : ∀ s, 0 ≤ P s) :
    Collection.Account δ t U μ β H i G M K L a k' Z₁ S Z Z' V f₀ f₁ 𝒳
      (fee e δ S D A t U β h x y κ₁ P) (programScore D P 𝒜₁)
      (κ₁ * bridgeSum (partialBins D A) δ τ₀ x y P) := by
  let Q : 𝒲 → ℝ := fun s => if ∀ j, afterAll δ (x j) (s j) = y j then P s else 0
  have hQ (s) : 0 ≤ Q s := by unfold Q; split; exact hp _; exact le_rfl
  have hk : 0 ≤ κ₁ := by have := z.hη; positivity
  refine ⟨fun o T => mul_nonneg hk (mul_nonneg (hQ o.1) (part_charge_nn z.positive_time)),
    ?_,?_,?_,?_⟩
  · intro o T
    unfold programScore
    split
    · exact hp _
    exact le_rfl
  · intro o T T' hc
    unfold fee
    rw [part_charge_clock z.band.fill.1 hc]
  · intro T
    unfold fee
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (part_charge_sum z.positive_time Q hQ) hk
  intro o T h₁
  unfold programScore at h₁ ⊢
  split
  · rename_i ha
    refine ⟨_,mul_nonneg hk (part_charge_nn z.positive_time),
      z.issue he cov ha₀ hR hm ha,?_⟩
    rw [fee,ite_eq_left (z.ends ha),mul_left_comm]
  rename_i hn
  rw [ite_eq_right hn] at h₁
  exact (lt_irrefl _ h₁).elim

end AH.Census.Group
