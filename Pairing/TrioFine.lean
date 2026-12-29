module

public import Pairing.TrioCoarse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fine-mesh choices common to all scan positions at the given volume -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "𝒱₀" => (denom q W)
local notation "𝒜₀" => (Sizes A K q W)

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] {δ : I → X}
    {t₀ U β μ ν η b' : ℝ}
local notation "Y₁" => (dilate t₀ U)

structure Lower (q W a Z : ℕ) (η b Y : ℝ) : Prop where
  fine : Fine (bottom q W) η Y
  base : 1024 ≤ Y
  height : b^(Z+8) ≤ Y
  guard : 12*collar a*denom q W ≤ Y^199

theorem Sizes.lower (s : 𝒜₀) (a Z : ℕ) (b' : ℝ) (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, Lower q W a Z η b' y := by
  have hh : Tendsto (fun y : ℝ => y^199) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_fine s.rate.1 hη,eventually_ge_atTop 1024,
    eventually_ge_atTop (b'^(Z+8)),hh.eventually (eventually_ge_atTop ((12:ℝ)*collar a*𝒱₀))]
      with y hf hy hb hg
  exact ⟨hf,hy,hb,hg⟩

def Almost (X : Type) [Fintype X] (t U β : ℝ) (m N : ℕ) :=
  (∀ T : Record X N, 0 ≤ Records.mass U β T) ∧
  (∀ k, N = side m*k → 8*Fintype.card X ≤ k) ∧
  ∃ L h, GapScales (dt N*(β*U/2)) (dilate t U) L h

theorem fine_mesh (X : Type) [Fintype X] (m : ℕ) (hU : 0 < U) (hβ : 0 < β) (hy : 1 ≤ Y₁) :
    ∀ᶠ N in atTop, Almost X t₀ U β m N := by
  have he : Tendsto (fun N => dt N*(β*U/2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using! Wire.dt_zero.mul_const (β*U/2)
  have hp : 0 < 1/Y₁ := by positivity
  have hm : 0 < side m := by positivity
  filter_upwards [Records.mass_nonneg X hU.le hβ.le,
    eventually_ge_atTop (side m*(8*Fintype.card X)),eventually_gt_atTop 0,
    he.eventually (ge_mem_nhds hp)] with N ha hb hn hc
  refine ⟨ha,fun k hk => ?_,gap_scales (by unfold dt; positivity) hy hc⟩
  rw [hk] at hb
  exact Nat.le_of_mul_le_mul_left hb hm

end AH.Census.Group.Trio
