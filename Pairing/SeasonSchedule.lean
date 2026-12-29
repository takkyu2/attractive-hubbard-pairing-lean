module

public import Pairing.SeasonClockwork
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Synchronize the observation, motion and pricing clocks before choosing the hopping ratio -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable {P : Design I K} (V : P.Dilute H ξ ν)
local notation "d₀" => Fintype.card I

namespace Dilute

structure Schedule (V : P.Dilute H ξ ν) (i : I) where
  B : ℕ
  q : ℕ
  W : ℕ
  ε : ℝ
  sizes : Trio.Sizes V.A B q W
  delay : (4/3)/(q:ℝ) ≤ delay I K ν
  small : 12*V.time B ≤ 1
  motion : V.fine B
  price : V.bill B < credit P H ξ/3
  positive : 0 < ε
  offer : V.offered i B q W ε

theorem ready (hx : 0 < ξ) (hy : ξ ≤ 1) :
    ∀ᶠ B in atTop, 12*V.time B ≤ 1 ∧ V.fine B ∧ V.bill B < credit P H ξ/3 := by
  have hb := credit_pos (P := P) (H := H) hx hy
  have hc := Trio.precision_bins d₀ V.count V.guard V.A V.extra V.horizon
  obtain ⟨η,hη,hm⟩ := V.prepared.roomy.fine V.count
  have he := Trio.precision_zero V.A
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/12)),
    he.eventually (ge_mem_nhds hη),
    hc.eventually (gt_mem_nhds (by positivity : 0 < credit P H ξ/3))]
    with j hs hu hp
  exact ⟨by unfold time; linarith only [hs],hm _ (Trio.precision_pos _ _).le hu,hp⟩

theorem schedule (i : I) (hx : 0 < ξ) (hy : ξ ≤ 1) : Nonempty (V.Schedule i) := by
  have hd := delay_pos I K ν
  obtain ⟨N,hN⟩ := eventually_atTop.mp (nat_event ((4/3)/(delay I K ν)))
  obtain ⟨B,⟨hs,hf,hp⟩,⟨q,W,hq,hn⟩,he⟩ :=
    ((V.ready hx hy).and ((Trio.eventual_sizes V.season.regime.active (max N 8)).and
      (Trio.offer_precision i V.A V.rim V.depth V.count_pos (le_refl 300)
        (le_refl 256) V.toll_ok.1 V.toll_ok.2))).exists
  obtain ⟨ε,hε,ho⟩ := he q W hq (by omega)
  have ht : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.many
  refine ⟨⟨B,q,W,ε,hq,(div_le_iff₀ ht).mpr ?_,hs,hf,hp,hε,ho⟩⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp (hN q (by omega))

end Dilute

end Design

end AH.Mosaic.Atlas
