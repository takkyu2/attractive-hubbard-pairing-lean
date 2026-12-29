module

public import Pairing.Edition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absolute mass of a closed configuration and of a cut configuration -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝒯" => Record X (side n)
local notation "𝓜" => spacetime δ t U μ β i₀

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕆" => Edition.coin D₀
local notation "𝕡" => Edition.prob D₀
local notation "𝔽" => Edition.closed D₀
local notation "𝕐" => Edition.opened D₀


def closedWeight (x : Ω) (T : 𝒯) :=
  𝕡 x * (Records.mass U β T * (𝓜 T).det^2)

def openWeight (p : Bool → X) (τ : Stamp (side n) (width X I)) (z : Bool)
    (x : Ω) (T : 𝒯) :=
  𝕡 x * (Records.mass U β T * (𝓜 T).adjugate (τ,p z) (τ,p (!z)) ^ 2)

local notation "𝕔" => Edition.closedWeight D₀
local notation "𝕠" => Edition.openWeight D₀

theorem closed_nn (x : Ω) (T : 𝒯) : 0 ≤ 𝕔 x T :=
  mul_nonneg (D₀.nn x) (mul_nonneg (D₀.pos T) (sq_nonneg _))

theorem open_nn (z : Bool) (x : Ω) (T : 𝒯) : 0 ≤ 𝕠 p τ z x T :=
  mul_nonneg (D₀.nn x) (mul_nonneg (D₀.pos T) (sq_nonneg _))

theorem cost (j : J) (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths) :
    (𝕍).cost j r f =
      if (D₀.scene j).accepted r (shut _) f then 𝕔 (𝕆 j) (𝔽 j r f) else 0 := by
  have hc := D₀.checked j
  refine (Stencil.cost (Z := 𝕎) (j := j) hc.distinct hc.known (D₀.prepared j) r f).trans ?_
  rw [D₀.scale (j := j) r (shut _) f,mul_assoc]
  rfl

theorem cut_cost (h : D₀.central p τ) (z : Bool) (j : J) (i : (D₀.scene j).L.I)
    (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths) :
    (𝕎).openFee j z i r f =
      if (D₀.scene j).accepted r (cut i z) f then 𝕠 p τ z (𝕆 j) (𝕐 z j i r f) else 0 := by
  unfold Stencil.openFee
  rw [D₀.scale (j := j) r (cut i z) f,mul_assoc,Scene.one_row]
  change (if (𝕎).passes j r (cut i z) f then
    𝕡 (𝕆 j) * (Records.mass U β (𝕐 z j i r f) *
      (𝓜 (𝕐 z j i r f)).adjugate ((D₀.scene j).ends.loss z) ((D₀.scene j).ends.gain z) ^ 2)
    else 0) = _
  rw [(h j).1,(h j).2]
  rfl

end Edition

end AH.Fibre.Lane
