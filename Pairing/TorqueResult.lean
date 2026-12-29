module

public import Pairing.Questions
public import Pairing.OrderOccupation
public import Pairing.TorqueThree
public import Pairing.TorqueTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two phases in a common grand-canonical window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

def Joint (K ν t U β : ℝ) (l : ℕ) : Prop :=
  (CubicPairs K ν t U β l ∧ SquarePairs K ν t U β l) ∧
    (∀ i, Turn3 K ν i t U β l) ∧ ∀ i, Turn2 K ν i t U β l

theorem joined (hk : 10^25 ≤ K) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), Small K ν ∧ Net K ν (Joint K ν) := by
  filter_upwards [small hk,pairs hk,turns3 hk,turns2 hk] with ν hv hp h₃ h₂
  exact ⟨hv,hp.net.both (h₃.both h₂)⟩

theorem Joint.observables (h : Joint K ν t U β l) :
    PairBounds (coefficient3 K) (coefficient2 K) exponent K ν t U β l ∧
      FluxBounds K ν t U β l := by
  obtain ⟨⟨hc,hs⟩,ht⟩ := h
  exact ⟨⟨hc.density_low,hc.density_high,hc.dilute,hs.density_low,hs.density_high,hs.dilute,
    hc.pointwise,hc.condensate,hs.decay,hs.below,hs.above⟩,ht⟩

theorem Small.superfluid (h : Small K ν) (ht : 0 < t) (hu : 0 < U)
    (hw : winter K ≤ ν*(β*AH.scale t U)) (hf : ∀ᶠ l in atTop, Joint K ν t U β l) :
    Superfluid K ν t U β := by
  have hb : 0 < β := by
    have hν := h.pos
    have hj : 0 < AH.scale t U := by unfold AH.scale; positivity
    have hm := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^24) ((winter_base K).trans hw)
    by_contra! e
    exact hm.not_ge (mul_nonpos_of_nonneg_of_nonpos hν.le
      (mul_nonpos_of_nonpos_of_nonneg e hj.le))
  refine ⟨Torque.pos h.factor_pos hb,Torque.pos zero_lt_one hb,?_,
    occupation h ht hu hb (hf.mono fun _ z => z.1.2)⟩
  filter_upwards [hf,Torque.small_spin h.factor_pos hb t U 3,
    Torque.small_spin zero_lt_one hb t U 2] with l hl h₃ h₂
  exact ⟨fun i => h₃.trans (hl.2.1 i).1,fun i => h₂.trans (hl.2.2 i).1⟩

theorem low_temperature : LowTemperature := by
  intro K hk
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (joined hk)
  refine ⟨coefficient3 K,coefficient2 K,exponent,a,coefficient3_pos hk,coefficient2_pos hk,
    exponent_pos,exponent_small,ha,?_⟩
  intro ν hv hn
  obtain ⟨hs,hp⟩ := he (show ν ∈ Set.Ioc 0 a from ⟨hv,hn⟩)
  obtain ⟨ε,hε,hi⟩ := (hp.and (eventually_mem_nhdsWithin
    (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  refine ⟨hs.target_pos,ε,hi,?_⟩
  intro t U ht hu hx
  have hh := hε t U ht hu hx
  exact ⟨hh.mono fun _ hl β hw => (hl β hw).observables,fun β hw =>
    hs.superfluid ht hu hw (hh.mono fun _ hl => hl β hw)⟩

end AH.Ordered
