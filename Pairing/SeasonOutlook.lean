module

public import Pairing.SeasonAlarm
public import Pairing.ScopeGroup
public import Pairing.SeasonRegion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Motion and charging budgets for backgrounds in the buffer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝑊₃" => (v ≤ relativeWidth I K₃)

variable {C Ω : Type} {d : C → C → ℕ} {ξ₈ : Mean Ω} {Q : Ω → C → Prop}
    {a₈ : ℝ} {Y : Ω → Finset C}

variable {C₈ : ℝ}
local notation "𝑉₂" => (budgetFactor r)
local notation "𝑉₅" => (bulk 1 (r+1)*Real.exp 1 / v^d₄)

structure Outlook (I : Type) [Fintype I] (m : ℕ) (σ D K v : ℝ) (r u : ℕ) (p C : ℝ) : Prop where
  review : Review I m σ D K v r u p
  count : PhysicalWindow m (budgetFactor r) (((r+1:ℕ):ℝ)+66)
    (tighten (tighten (tighten (tighten p)))) 2
  motion : (bulk 1 (r+1)*Real.exp 1/v^Fintype.card I)*limitDensity I*
    Real.exp (8*(Fintype.card I:ℝ))*(m:ℝ)^(2+1) ≤ Real.exp m
  network : Scanning I m C
  menu : 4*Real.exp 1 ≤ Real.exp (netLog I m)

theorem Protocol.outlook (h : 𝕋) (hv : 𝑊₃) (D₈ : ℝ) (u₈ : ℕ)
    {y : ℝ} (hy : 0 < y) (hc : 0 ≤ C₈) :
    ∀ᶠ m in atTop, ∀ σ, Motion.zone m σ → Outlook I m σ D₈ K₃ v r u₈ y C₈ := by
  have ht : 0 < tighten (tighten (tighten (tighten y))) := by unfold tighten; positivity
  filter_upwards [h.review hv D₈ u₈ hy,physical_window ht 𝑉₂ (((r+1:ℕ):ℝ)+66) 2,
    pow_event (𝑉₅ * limitDensity I * Real.exp (8*(d₄:ℝ))) (2+1),scanning_event I hc,
    net_log_event I (4*Real.exp 1) 0] with j he ha hb hf hh y₀ h₀
  exact ⟨he y₀ h₀,ha,hb,hf,by simpa using hh⟩

theorem net_price (I : Type) [Fintype I] (m : ℕ) :
    Real.exp (-(netLog I m)) ≤ (watchCost I m) := by
  rw [netLog,watchCost]
  split
  · exact le_rfl
  exact Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) m])

end AH.Mosaic.Atlas
