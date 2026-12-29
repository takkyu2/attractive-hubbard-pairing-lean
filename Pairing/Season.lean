module

public import Pairing.MosaicName
public import Pairing.FuelLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parameter order for displacement, thinning and the macroscopic scan -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I

structure Protocol (I : Type) [Fintype I] (K v b q p H : ℝ) (r : ℕ) : Prop where
  dim : Fintype.card I = 2 ∨ Fintype.card I = 3
  radius : 1 ≤ r
  scale : 10^25 ≤ K
  travel : 1 ≤ b
  bound : 512*Real.exp 1*scanFactor I (bandPrice K) (physicalFactor K)*fare I b ≤ 1/2
  pos : 0 < v
  share : v ≤ 1/8
  width : b*v+b*v ≤ 4
  price : 0 < p
  maxPrice : p ≤ 1
  output : 0 < q
  paid : p ≤ tighten q
  names : 1 ≤ H
  keep : Real.exp (-H) ≤ (tighten (tighten q))^(r+1)

theorem protocol (hd : d₄ = 2 ∨ d₄ = 3) (hr : 1 ≤ r) (hk : 10^25 ≤ K₃)
    (hq : 0 < q) (hu : q ≤ 1) :
    ∃ b, 1 ≤ b ∧ ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ᶠ H : ℝ in atTop,
      Protocol I K₃ v b q (tighten q) H r := by
  obtain ⟨b,hb,he⟩ := travel_radius I K₃
  have h₁ : 0 < tighten q := by unfold tighten; positivity
  have h₂ : 0 < tighten (tighten q) := by unfold tighten; positivity
  refine ⟨b,hb,?_⟩
  have hv := eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)
  filter_upwards [hv,nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    nhdsWithin_le_nhds (ge_mem_nhds (by positivity : (0:ℝ) < 2/b))] with y hy h₃ h₄
  have hx := (le_div_iff₀ (by linarith only [hb] : 0 < b)).mp h₄
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (-Real.log
    (tighten (tighten q)^(r+1)))] with z hz hz'
  refine ⟨hd,hr,hk,hb,he,hy,h₃,by linarith only [hx],h₁,(smaller_fee hq.le hu).2,
    hq,le_rfl,hz,?_⟩
  exact (Real.le_log_iff_exp_le (pow_pos h₂ _)).mp (by linarith only [hz'])

end AH.Mosaic.Atlas
