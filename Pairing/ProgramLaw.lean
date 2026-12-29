module

public import Pairing.WalkLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum all pin windows first and retain only independent free walks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable [Fintype B] [Nonempty J] {ι : Type} [Fintype ι] {x y : ι → X}
  {s : Scripts ι B I} {o : Program ι I D} {T' : Record X (side n)} {A : ℝ}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => duration S τ₀
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "𝒲" => Scripts ι B I
local notation "ℙ" => Program ι I D
local notation "Q₁" => replay e δ D x s

def walkCharge (e : J ↪ X) (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n) (t U β : ℝ)
    (h : ℕ) (x : ι → X) (o : Program ι I D) (T : Record X (side n)) :=
  fleet D (β*scale t U) o.1 * likelihood e S D T (replay e δ D x o.1) t β h o.2

local notation "𝒞" => walkCharge e δ S D t U β h x

omit [Fintype X]

theorem charge_clock (hd : Layout S D) (hc : sameClock T T') : 𝒞 o T = 𝒞 o T' := by
  exact congrArg (fleet D τ₀ o.1 * ·) (likelihood_clock (q := replay e δ D x o.1)
    (t := t) (β := β) (h := h) (w := o.2) (e := e) hd hc)

theorem charge_nn (hτ : 0 ≤ τ₀) : 0 ≤ 𝒞 o T := mul_nonneg (fleet_nn hτ) likelihood_nn

private theorem sigma_le {α : Type} {Y : α → Type} [Fintype α] [∀ a, Fintype (Y a)]
    (F G : α → ℝ) (R : ∀ a, Y a → ℝ)
    (hF : ∀ a, 0 ≤ F a) (hG : ∀ a, 0 ≤ G a) (hr : ∀ a, ∑ b, R a b ≤ 1) :
    ∑ o : Sigma Y, F o.1 * (G o.1 * R o.1 o.2) ≤ ∑ a, F a * G a := by
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun s _ => ?_
  dsimp only
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hG _) (hr _)) (hF _)

private theorem product_law {α : Type} [Fintype α] [DecidableEq α] {Y : α → Type} [∀ a, Fintype (Y a)]
    (W : ∀ a, Y a → ℝ) (hw : ∀ a b, 0 ≤ W a b) (ht : ∀ a, ∑ b, W a b ≤ 1) :
    (∑ w : ∀ a, Y a, ∏ a, W a (w a)) ≤ 1 := by
  rw [← Fintype.prod_sum]
  exact prod_le_one₀ (fun i _ => sum_nonneg fun j _ => hw i j) (fun i _ => ht i)

omit [Fintype I] in
theorem on_windows :
    (∑ w : Windows D s, likelihood e S D T Q₁ t β h w) ≤ 1 :=
  product_law (Y := fun a => Fin (D (slotOf s a)).len)
    (fun a => chooseTime T (D (slotOf s a)) Φ ((Q₁) a).arrival ((Q₁) a).departure t β h)
    (fun _ _ => time_nn) (fun _ => sum_chooseTime)

theorem charge_sum (hτ : 0 ≤ τ₀) (F : 𝒲 → ℝ) (hf : ∀ s, 0 ≤ F s) :
    ∑ o : ℙ, F o.1 * 𝒞 o T ≤ ∑ s, F s * fleet D τ₀ s :=
  sigma_le (Y := Windows D) F (fleet D τ₀)
    (fun s w => likelihood e S D T (replay e δ D x s) t β h w) hf
    (fun _ => fleet_nn hτ) (fun _ => on_windows)

theorem charge_bound (hτ : 0 ≤ τ₀) : ∑ o, 𝒞 o T ≤ 1 := by
  have ha := charge_sum (T := T) (e := e) (δ := δ) (S := S) (D := D) (x := x) (h := h)
    hτ (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at ha
  exact ha.trans (fleet_sum _ _ _ hτ)

theorem charge_eq (hp : fills S D) (w : Windows D s) (ν E : ℝ) :
    ((1+6*η)^K * leapMass D Q₁ τ₀ * likelihood e S D T Q₁ t β h w) *
      Real.exp ((ν-2*d₀)*k₀*Δ + E) =
    ((1+6*η)^K * Real.exp (ν*k₀*Δ + E)) * 𝒞 ⟨s,w⟩ T := by
  rw [walkCharge,fleet_factor (e := e) (δ := δ) (x := x) hp,
    show (ν-2*d₀)*k₀*Δ + E = (ν*k₀*Δ+E) + -(2*(d₀:ℝ))*k₀*Δ by ring,
    Real.exp_add]
  ring

end AH.Census.Group
