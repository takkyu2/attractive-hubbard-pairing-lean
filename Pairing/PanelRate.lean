module

public import Pairing.SpatialGauge
public import Pairing.InternalBill
public import Pairing.Perimeter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Cut derivatives of physical loads -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U
local notation "P₀" => envelope (length (m := m) g) Y

local notation "Γ" => spatial g i
local notation "D₁" => tangent δ i M₀
local notation "D₂" => tangent δ i M₂
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "Q₁" => Flux.Gauge.lift Γ Prod.snd Prod.snd
local notation "P₁" => envelope (length (m := m) g) (Y/2)
local notation "H₀" => expense t β Y m

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}
local notation "L₀" => leftAt δ t β k T j (Subtype.val : B → Label m X)
local notation "R₀" => rightAt δ t β k T h (Subtype.val : B → Label m X)
def internalRate (l : ℕ) (b p : ℝ) := Flux.Gauge.toll (14*(side l:ℝ)) (2*b^163) p

theorem internalRate_mono {y : ℝ} {p q : ℝ} (hp : p ≤ q) :
    internalRate l y p ≤ internalRate l y q := by
  unfold internalRate Flux.Gauge.toll
  gcongr

theorem lifted_internal (hY : 2 ≤ Y) (hg : shielded δ t U μ β T A L i) :
    Controls ((Γ).lift (Prod.snd ∘ c₁) (Prod.snd ∘ r₁) (pulled Λ A M₀)⁻¹)
      (Flux.Gauge.flat (Labels Λ A) (2*Y^163)) := by
  apply ((Γ).lift_nn _ _ _).mono
  intro x y
  have hu : 1 ≤ Y := by linarith
  have hb : 2 ≤ Y^10 := hY.trans ((pow_one Y).symm.le.trans (pow_le_pow_right₀ hu (by decide)))
  let f := separation g (r₁ y).2
  have hh := hg x y f (space_lip g _) (separation_self g _)
  change |(pulled Λ A M₀)⁻¹ x y| * (2:ℝ)^separation g (c₁ x).2 (r₁ y).2 ≤ _
  rw [separation_swap]
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb _).trans
    (pow_le_pow_right₀ (one_le_pow₀ hu) (le_max_left _ _))) (abs_nonneg _)

theorem load_rate (hd : Simple δ) (hY : 2 ≤ Y)
    (ha : (pulled Λ A M₀).det ≠ 0) (hg : shielded δ t U μ β T A L i)
    {p : ℝ} (hb : Patch.volume (pulled Λ A Λ) ≤ p) {u w : κ → ℝ}
    (hl : ∀ x, leftSize (Matrix.submatrix M₀ j c₁) x ≤ u x)
    (hr : ∀ x, rightSize (Matrix.submatrix M₀ r₁ h) x ≤ w x) (z : X) :
    (Γ).Pays (Prod.snd ∘ h) ((Γ).atCut z (Prod.snd ∘ j) (Prod.snd ∘ h)
      (Flux.applied M₀ r₁ c₁ j h) (Flux.variation M₀ D₁ r₁ c₁ j h))
      (veil u w (internalRate l Y p)) z := by
  have hyn : 0 ≤ Y := by linarith
  have hc : 0 ≤ Patch.volume (pulled Λ A Λ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hh := Flux.Gauge.load_bound (v := Prod.snd ∘ j) (w := Prod.snd ∘ h) ha
    (lifted_internal g hY hg)
    (short_lift g i (D := Matrix.submatrix M₀ r₁ h) (fun _ _ he => nearby i he))
    (part_rate g i hd z T t U μ β r₁ c₁)
    (short_derivative g i (D := Matrix.submatrix M₀ j c₁) hd z (fun _ _ he => nearby i he))
    (short_derivative g i (D := Matrix.submatrix M₀ r₁ h) hd z (fun _ _ he => nearby i he))
  have hnn : 0 ≤ internalRate l Y (Patch.volume (pulled Λ A Λ)) := by
    unfold internalRate Flux.Gauge.toll; positivity
  exact Flux.Gauge.widen hh hnn (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (internalRate_mono hb) hl hr

end AH.Sweep.Beacon
