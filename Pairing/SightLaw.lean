module

public import Pairing.SightAlert
public import Pairing.CubeTotal
public import Pairing.PinnedSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use the actual normalized electronic record distribution at fixed mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

def samples (δ : I → X) (t U μ β : ℝ) (i : I) (N : ℕ) : Cubic.Mass (Record X N) :=
  ⟨univ,probMass δ t U μ β i,fun _ _ => prob_nn ..⟩

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem cloud_grants {Ω R : Type} [Fintype Ω] {Z : Ω → Finset R} {p : Ω → ℝ} {w : R → ℝ}
    {A : ℝ} (h : Cloud Z p A w) (hn : ∀ o ∈ univ, 0 ≤ p o)
    (hp : 0 < (Cubic.Mass.mk univ p hn).total) (hb : A ≤ 8*(Cubic.Mass.mk univ p hn).total) :
    Cubic.Grants ((Cubic.Mass.mk univ p hn).law hp) Z 8 w := by
  let H := Cubic.Mass.mk univ p hn
  intro S
  have hh := h.cost S
  change H.sum (fun o => QXY.Ray.bit (S ⊆ Z o)) / H.total ≤ _
  rw [div_le_iff₀ hp]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb (prod_nonneg fun r _ => h.price r)).trans_eq
    (by ring : 8*H.total * (∏ r ∈ S, w r) = _))
  refine le_trans ?_ hh
  simp [H,Cubic.Mass.sum,QXY.Ray.bit,sum_filter]

theorem eventually_mass (δ : I → X) (t μ : ℝ) (i : I) (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ N in atTop, Z δ t U μ β / 2 ≤ (samples δ t U μ β i N).total ∧
      ∀ f, (samples δ t U μ β i N).sum f = Census.Group.fullSample δ t U μ β i f := by
  have hp := Z_pos δ t U μ β
  have he := grid_partition δ t U μ β i
  filter_upwards [he.eventually (le_mem_nhds (show Z δ t U μ β / 2 < Z δ t U μ β by linarith)),
    Records.mass_nonneg X hU.le hβ.le] with N hn hm
  constructor
  · rw [Cubic.Mass.sum_total]
    simpa only [samples,probMass,fun R => abs_of_nonneg (hm R),grid_value] using hn
  intro f
  unfold Census.Group.fullSample
  refine sum_congr rfl fun R _ => ?_
  simp only [samples,probMass,abs_of_nonneg (hm _),grid_value,mul_comm]

end AH.Sweep.Beacon
