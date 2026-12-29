module

public import Pairing.SeasonPrices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realize the cap, motion and scanning scales throughout a dilute interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable (P : Design I K)

def incoming (ξ : ℝ) := tighten (samplePrice ξ)

def admits (H ξ : ℝ) : Prop :=
  Protocol I K P.v P.b (samplePrice ξ) (incoming ξ) H P.radius

theorem eventual_admits (hx : 0 < ξ) (hy : ξ ≤ 1) :
    ∀ᶠ H in atTop, P.admits H ξ := by
  have hq := sample_pos hx
  have hu := sample_le hx hy
  have h₂ : 0 < tighten (tighten (samplePrice ξ)) := by unfold tighten; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop
    (-Real.log (tighten (tighten (samplePrice ξ))^(P.radius+1)))] with z hz hz'
  refine ⟨P.dim,by unfold radius; omega,P.scale,P.travel,P.bound,P.pos,P.share,P.width,
    by unfold incoming tighten; positivity,(smaller_fee hq.le hu).2,
    hq,le_rfl,hz,?_⟩
  exact (Real.le_log_iff_exp_le (pow_pos h₂ _)).mp (by linarith only [hz'])

def load := 2*bulk 1 (P.radius+1)*(64*physicalFactor K/P.v)+2

structure Prepared (P : Design I K) (H ξ : ℝ) (m : ℕ) (σ : ℝ) : Prop where
  outlook : Outlook I m σ P.D K P.v P.radius 2 (samplePrice ξ) P.C
  roomy : Roomy I 1 m σ P.D P.R (P.discount H ξ) ((m:ℝ)^4)
  cap : P.load ≤ (m:ℝ)
  padded : 6*(2*P.s)+4100 ≤ pad m

structure Dilute (P : Design I K) (H ξ ν : ℝ) where
  m : ℕ
  w : ℕ
  σ : ℝ
  a : ℕ
  A : ℕ
  season : Season I K P.v P.b (samplePrice ξ) (incoming ξ) H P.radius ν m w σ a A
  prepared : P.Prepared H ξ m σ

theorem eventual_padding : ∀ᶠ m in atTop, 6*(2*P.s)+4100 ≤ pad m := by
  let R := 6*(2*P.s)+4100
  have h : Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (R:ℝ))] with m hm
  change R ≤ ⌈64*Real.sqrt (m:ℝ)⌉₊
  exact Nat.cast_le.mp ((le_trans hm (le_mul_of_one_le_left
    (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 64))).trans (Nat.le_ceil _))

theorem dilute (ha : P.admits H ξ) (hx : 0 < ξ) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Nonempty (P.Dilute H ξ z) := by
  have h : ∀ᶠ j in atTop, ∀ y, Motion.zone j y → P.Prepared H ξ j y := by
    filter_upwards [Protocol.outlook ha P.relative P.D 2 (sample_pos hx) P.cost,
      roomy_growing P.dim (zero_le_one.trans P.positive_D) P.escape (P.discount_pos H hx) 1,
      nat_event P.load,P.eventual_padding] with j ho hr hl hp
    exact fun y hy => ⟨ho _ hy,hr _ hy,hl,hp⟩
  filter_upwards [Protocol.dilute ha h] with z hz
  obtain ⟨m,w,s,a,A,hs,hp⟩ := hz
  exact ⟨⟨m,w,s,a,A,hs,hp⟩⟩

end Design

end AH.Mosaic.Atlas
