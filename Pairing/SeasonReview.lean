module

public import Pairing.SeasonRegion
public import Pairing.VeilRestrict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recording the physical test radii in the dimension-dependent metric -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝑊₃" => (v ≤ relativeWidth I K₃)

variable {C Ω : Type} {d : C → C → ℕ} {ξ₈ : Mean Ω} {Q : Ω → C → Prop}
    {a₈ : ℝ} {Y : Ω → Finset C}
local notation "𝑊ₐ" => (((r+2:ℕ):ℝ)+66)

def watchMetric (I : Type) [Fintype I] (d : C → C → ℕ) :=
  if Fintype.card I = 2 then Dyadic.metric d else d

theorem watch_below (I : Type) [Fintype I] (d : C → C → ℕ) (x y : C) :
    watchMetric I d x y ≤ d x y := by
  unfold watchMetric
  split
  · exact Dyadic.compact_le _
  exact le_rfl

theorem watch_measure (I : Type) [Fintype I] (hd : Measure d) : Measure (watchMetric I d) := by
  unfold watchMetric
  split
  · exact Dyadic.measure hd
  exact hd

theorem watch_rare (I : Type) [Fintype I] (h : Rare ξ₈ d Y p) : Rare ξ₈ (watchMetric I d) Y p :=
  h.restrict (f := id) injective_id (watch_below I d) (fun _ _ hy => hy)

structure Review (I : Type) [Fintype I] (m : ℕ) (σ D K v : ℝ) (r u : ℕ) (p : ℝ) : Prop where
  width : v ≤ relativeWidth I K
  scale : Patrol I m σ D (watchRegion I v r) (u*Real.exp 1)
  price : 0 < p
  planar : Dyadic.Schedule m (2*3) (((r+2:ℕ):ℝ)+66) (tighten (tighten (tighten (tighten p)))) 0 1
  cubic : PhysicalWindow m (2*3) (((r+2:ℕ):ℝ)+66) (tighten (tighten (tighten (tighten p)))) 0

theorem Protocol.review (h : 𝕋) (hv : 𝑊₃) (D₈ : ℝ) (u₈ : ℕ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ m in atTop, ∀ σ, Motion.zone m σ → Review I m σ D₈ K₃ v r u₈ y := by
  have ht : 0 < tighten (tighten (tighten (tighten y))) := by unfold tighten; positivity
  filter_upwards [h.patrol D₈ u₈, Dyadic.schedule ht (by norm_num : (0:ℝ) ≤ 2*3) 𝑊ₐ 0 1,
    physical_window ht (2*3) 𝑊ₐ 0] with j he ha hb y₀ h₀
  exact ⟨hv,he y₀ h₀,hy,ha,hb⟩

end AH.Mosaic.Atlas
