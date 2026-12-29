module

public import Pairing.TimeFleet
public import Pairing.ProgramLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Program weights for a proper subset of the bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}

variable [Fintype B] [Nonempty J] {ι : Type} [Fintype ι] {x y : ι → X}
  {s : Scripts ι B I} {o : Program ι I D} {T' : Record X (side n)} {A : Finset B}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => partTime D A τ₀
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "𝒲" => Scripts ι B I
local notation "ℙ" => Program ι I D
local notation "Q₁" => replay e δ D x s

def partCharge (e : J ↪ X) (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n) (A : Finset B) (t U β : ℝ)
    (h : ℕ) (x : ι → X) (o : Program ι I D) (T : Record X (side n)) :=
  fleet (partialBins D A) (β*scale t U) o.1 * likelihood e S D T (replay e δ D x o.1) t β h o.2

local notation "𝒞" => partCharge e δ S D A t U β h x

omit [Fintype X]

theorem part_charge_clock (hd : Layout S D) (hc : sameClock T T') : 𝒞 o T = 𝒞 o T' := by
  exact congrArg (fleet (partialBins D A) τ₀ o.1 * ·) (likelihood_clock (q := replay e δ D x o.1)
    (t := t) (β := β) (h := h) (w := o.2) (e := e) hd hc)

theorem part_charge_nn (hτ : 0 ≤ τ₀) : 0 ≤ 𝒞 o T := mul_nonneg (fleet_nn hτ) likelihood_nn

private theorem sigma_le {α : Type} {Y : α → Type} [Fintype α] [∀ a, Fintype (Y a)]
    (F G : α → ℝ) (R : ∀ a, Y a → ℝ)
    (hF : ∀ a, 0 ≤ F a) (hG : ∀ a, 0 ≤ G a) (hr : ∀ a, ∑ b, R a b ≤ 1) :
    ∑ o : Sigma Y, F o.1 * (G o.1 * R o.1 o.2) ≤ ∑ a, F a * G a := by
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun s _ => ?_
  dsimp only
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hG _) (hr _)) (hF _)

theorem part_charge_sum (hτ : 0 ≤ τ₀) (F : 𝒲 → ℝ) (hf : ∀ s, 0 ≤ F s) :
    ∑ o : ℙ, F o.1 * 𝒞 o T ≤ ∑ s, F s * fleet (partialBins D A) τ₀ s :=
  sigma_le (Y := Windows D) F (fleet (partialBins D A) τ₀)
    (fun s w => likelihood e S D T (replay e δ D x s) t β h w) hf
    (fun _ => fleet_nn hτ) (fun _ => on_windows)

theorem part_charge_eq (hs : ∀ j b, b ∉ A → s j b = none) (w : Windows D s) (ν E : ℝ) :
    ((1+6*η)^K * leapMass D Q₁ τ₀ * likelihood e S D T Q₁ t β h w) *
      Real.exp ((ν-2*d₀)*k₀*Δ + E) =
    ((1+6*η)^K * Real.exp (ν*k₀*Δ + E)) * 𝒞 ⟨s,w⟩ T := by
  rw [partCharge,part_factor (e := e) (δ := δ) (x := x) hs,
    show (ν-2*d₀)*k₀*Δ + E = (ν*k₀*Δ+E) + -(2*(d₀:ℝ))*k₀*Δ by ring,
    Real.exp_add]
  ring

end AH.Census.Group
