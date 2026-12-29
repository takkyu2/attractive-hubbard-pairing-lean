module

public import Pairing.SeasonPrepare
public import Pairing.SeasonOutlook
public import Pairing.Corridor
public import Pairing.SizeWide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial constants fixed before the density and the temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

/-- Geometry and motion parameters independent of density, volume and the fine clock. -/
structure Design (I : Type) [Fintype I] (K : ℝ) where
  b : ℝ
  v : ℝ
  D : ℝ
  R : ℝ
  C : ℝ
  s : ℕ
  dim : Fintype.card I = 2 ∨ Fintype.card I = 3
  scale : 10^25 ≤ K
  travel : 1 ≤ b
  bound : 512*Real.exp 1*scanFactor I (bandPrice K) (physicalFactor K)*fare I b ≤ 1/2
  pos : 0 < v
  share : v ≤ 1/8
  width : b*v+b*v ≤ 4
  relative : v ≤ relativeWidth I K
  original : b ≤ D
  corridor : 48+v ≤ D*v
  ceiling : 2*b < R
  escape : leak I R ≤ floorMass I/8
  extend : 24+(D+1)*v ≤ C*v
  cost : 0 ≤ C
  rooms : 3*(2*D+R+1)+2 ≤ s*4
  positive : 1 ≤ s

theorem design (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
    (hk : 10^25 ≤ K) : Nonempty (Design I K) := by
  obtain ⟨b,hb,hb'⟩ := travel_radius I K
  obtain ⟨r,hr,hr'⟩ := tube_width I
  have hb₀ := zero_lt_one.trans_le hb
  let v := min (relativeWidth I K) (min (1/8) (2/b))
  have hv : 0 < v := lt_min (relative_pos I hk) (lt_min (by norm_num) (by positivity))
  have hw : v ≤ 1/8 := (min_le_right ..).trans (min_le_left ..)
  have ht : v*b ≤ 2 := (le_div_iff₀ hb₀).mp ((min_le_right ..).trans (min_le_right ..))
  let D := b+48/v
  let R := r+2*b
  have hD : b ≤ D := le_add_of_nonneg_right (by positivity)
  have hR : 2*b < R := lt_add_of_pos_left _ (zero_lt_one.trans_le hr)
  have hleak : leak I R ≤ leak I r := by
    unfold Motion.leak
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold R; linarith only [hb])) (by positivity)) (by positivity)
  obtain ⟨j,hj⟩ := exists_nat_gt (3*(2*D+R+1)+2)
  refine ⟨⟨b,v,D,R,D+1+24/v,j+1,hd,hk,hb,hb',hv,hw,by linarith only [ht],
    min_le_left ..,hD,?_,hR,hleak.trans hr',?_,?_,?_,Nat.succ_pos j⟩⟩
  · unfold D
    rw [add_mul,div_mul_cancel₀ _ hv.ne']
    linarith only [le_mul_of_one_le_left hv.le hb]
  · rw [add_mul (D+1),div_mul_cancel₀ _ hv.ne',add_comm]
  · have := hb₀.trans_le hD
    positivity
  push_cast
  linarith only [hj,Nat.cast_nonneg (α := ℝ) j]

namespace Design

variable (P : Design I K)

def belt := 3*(2*P.s)+4096
def outer := 2*P.s+(2*(P.belt+1)+4)+2
def radius := P.outer+3
def span := 4*P.s+1
def envelope (w : ℕ) (σ : ℝ) := (((2*1+4)*(4*w):ℕ):ℝ) + P.D*σ

theorem positive_D : 1 ≤ P.D := P.travel.trans P.original
theorem positive_R : 0 ≤ P.R := by linarith only [P.travel,P.ceiling]
theorem narrow : P.s+3 ≤ P.radius := by unfold radius outer; omega
theorem below : P.s ≤ P.belt := by unfold belt; omega
theorem lanes : 4 ≤ P.span := by unfold span; have := P.positive; omega

end Design

end AH.Mosaic.Atlas
