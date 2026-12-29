module

public import Pairing.AxisJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Square stiffness on both physical axes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

theorem turns2 (hk : 10^25 ≤ K) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), Net K ν (fun t U β l => ∀ i, Turn2 K ν i t U β l) := by
  obtain ⟨P⟩ := design (I := Bool) (.inl Fintype.card_bool) hk
  obtain ⟨R,hR,ha⟩ := P.sheet_rates Veil.planar_pos price_le
  filter_upwards [small hk,P.dilute ha Veil.planar_pos] with ν hv hV
  obtain ⟨V⟩ := hV
  have hp := V.width_pos
  let : NeZero V.w := ⟨hp.ne'⟩
  refine Net.all (F := Turn2 K ν) fun i => ?_
  obtain ⟨S⟩ := V.schedule i Veil.planar_pos price_le
  obtain ⟨e,he,hs⟩ := S.flat Veil.planar_pos price_le
  unfold Net
  filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds (hv.positive he))]
    with ε hε t U ht hu hx
  have h : t/U < cutoff ν e := hx.trans_le hε
  filter_upwards [eventually_ge_atTop (limitSize ν S.lower),S.steady ht hu]
    with l hl hz β hw
  obtain ⟨hl₁,hl₂⟩ := size_test hl
  have hr := hv.region ht hu h hw
  have hg := hs t U β ht hu (lt_min_iff.mp h).1 hw l hl₁
  have hm := hg.response R rfl hR hr.window zero_lt_one hz
    (Torque.size_two l)
    sheet_same (stack2_view i) (simple_square l) (by simp)
  rw [Fintype.card_bool] at hm
  exact ⟨hm,planar_response_upper hr l hl₂ hv.base i⟩

end AH.Ordered
