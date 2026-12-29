module

public import Pairing.EditionCoverage
public import Pairing.QuotaAtoms
public import Pairing.SightLaw
public import Pairing.ScopeBase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact expectation of any observable before restricting to successful recordings -/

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
local notation "𝔼" => Edition C J Ω δ n t U μ β i₀

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕊" => Edition.scene D₀ j
local notation "𝕃" => Scene.L 𝕊
local notation "𝔸" => Scene.ends 𝕊
local notation "𝔹" => Scene.matrix 𝕊 δ t U μ β i₀
local notation "𝔾" => Frame.measured 𝕃 𝔸 𝔹
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕡" => Edition.prob D₀
local notation "𝔽" => Edition.closed D₀

local notation "𝕔" => Edition.closedWeight D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)

open Veil QXY.Ray
variable {α : Mean Ω} {P₀ : Mean (Record X (side n))} {H p₀ : ℝ}
local notation "𝕏" => Beacon.samples δ t U μ β i₀ (side n)
local notation "𝔼₀" => (𝒯 × Ω)
local notation "𝕮" => 0 < Cubic.Mass.total 𝕏

def mixLaw {Λ : Type} (α : Mean Ω) (P : Mean Λ) : Mean (Λ × Ω) :=
  P.bind fun x => α.map (Prod.mk x)

include D₀ in
theorem samples_eq : (𝕏).total = 𝕫 := by
  rw [Cubic.Mass.sum_total]
  simp only [Beacon.samples,Sweep.probMass,fun T => abs_of_nonneg (D₀.pos T)]
  rfl

theorem average (hα : ∀ x, 𝕡 x = Quotas.prob α x) (hz : 𝕮) (F : 𝔼₀ → ℝ) :
    (∑ x, ∑ T, 𝕔 x T * F (T,x)) = 𝕫 * mixLaw α ((𝕏).law hz) F := by
  rw [sum_comm,← D₀.samples_eq]
  refine Eq.trans ?_ ((𝕏).full hz (fun T => α (fun x => F (T,x)))).symm
  refine sum_congr rfl fun T _ => ?_
  change (∑ x, (𝕡 x * (Records.mass U β T * (𝓜 T).det^2)) * F (T,x)) =
    Sweep.probMass δ t U μ β i₀ T * α (fun x => F (T,x))
  rw [← Quotas.integral α (fun x => F (T,x)),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hα,Sweep.probMass,abs_of_nonneg (D₀.pos T),Sweep.grid_value]
  ring

theorem stock (b c : ℝ) (j : J) (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths) (o : C) :
    (𝕍).stock b c j r f o = (D₀.scene j).tests.leftover b c r f o :=
  (D₀.scene j).tests.carry_leftover (D₀.scene j).ends ((D₀.scene j).matrix δ t U μ β i₀)

theorem live (r : (𝕃).Perm) (f : (𝕃).Paths) (h : (𝕍).cost j r f ≠ 0) :
    (𝕊).accepted r (shut _) f ∧ (𝓜 (𝔽 j r f)).det ≠ 0 := by
  rw [D₀.cost] at h
  split at h
  next ha =>
    refine ⟨ha,fun he => h ?_⟩
    unfold closedWeight
    rw [he]
    simp
  exact (h rfl).elim

end Edition

end AH.Fibre.Lane
