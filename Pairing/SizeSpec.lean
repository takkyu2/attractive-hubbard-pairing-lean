module

public import Pairing.SizeZero
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A common mesh threshold, chosen after the background size -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

theorem soloPrice_le (hm : 1 ≤ (m:ℝ)) (hj : j ≤ k) : soloPrice I j m ≤ soloPrice I k m := by
  unfold soloPrice
  have ht := smallFee_nn (I := I) hm
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)) ht))
    (by norm_num)) (by positivity)

def Fits (I : Type) [Fintype I] (m N k : ℕ) (σ D H ε η : ℝ) :=
  let A := regime I m σ
  let w := runway I m σ
  let R := (m:ℝ)^2*w
  let E := permission I m σ
  (∀ j ≤ N, costTest I A (w^2) R σ (1/w) E η j ≤ floorMass I/8/σ^Fintype.card I) ∧
  (∀ j ≤ k, ∀ T ≤ 4*σ^2, max (penaltyPair I A (w^2) R (1/w) (σ/2) T η j) 0 ≤
    ε/σ^Fintype.card I) ∧
  (∀ (L : ℕ) (B : Type) [Fintype B] (d : B → ℕ) (u : B → ℝ),
    σ ≤ L → 2*(H*σ) ≤ L → Function.Injective d → (∀ b, 0 ≤ u b) → (∀ b, u b ≤ η) →
    2*σ^2 ≤ ∑ b, u b → (∑ b, u b) ≤ 4*σ^2 →
    Timetable I L A d u (w^2) R σ H D (1/w) η)

structure ScaleReady (I : Type) [Fintype I] (k m : ℕ) (σ D H ε : ℝ) : Prop where
  broad : Broad I m σ D
  positive : 0 < permission I m σ
  fine : ∀ N : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 ≤ η → η ≤ η₀ → Fits I m N k σ D H ε η

theorem Broad.resolve (h : Broad I m σ D) (hd : d₁ = 2 ∨ d₁ = 3)
    (hD : 0 ≤ D) (hH : leak I H ≤ α₀/8) (hε : 0 < ε)
    (hc : reservePrice I m ≤ α₀/32) (hp : soloPrice I k m ≤ ε/2) :
    ScaleReady I k m σ D H ε := by
  refine ⟨h,mul_pos (quota_pos I) h.divisor_pos,?_⟩
  intro N
  obtain ⟨η₁,hη₁,hf⟩ := (h.bench hd hD hH).refine
  have hh : 0 < α₀/32 := div_pos (floor_pos I) (by norm_num)
  obtain ⟨η₂,hη₂,hf'⟩ := mesh_extra h.window.positive
    (lt_min hh (half_pos hε)) I m (max N k)
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro η hη hη'
  have hg := hf' η hη (hη'.trans (min_le_right ..))
  refine ⟨fun j hj => h.price (by omega) hc ?_,fun j hj T hT => h.discount hT
      ((soloPrice_le h.unit hj).trans hp) ?_ hε.le,
    hf η hη (hη'.trans (min_le_left ..))⟩
  · exact (hg j (hj.trans (le_max_left ..))).trans (min_le_left ..)
  exact (hg j (hj.trans (le_max_right ..))).trans (min_le_right ..)

theorem prepare_scale (hd : d₁ = 2 ∨ d₁ = 3)
    (hD : 0 ≤ D) (hH : leak I H ≤ α₀/8) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ σ, zone m σ → ScaleReady I k m σ D H ε := by
  have hh : 0 < α₀/32 := div_pos (floor_pos I) (by norm_num)
  filter_upwards [broad_scales I D,(reserve_zero (I := I)).eventually (ge_mem_nhds hh),
    (solo_zero (I := I) (k := k)).eventually (ge_mem_nhds (half_pos hε))]
    with j hj hc hp
  exact fun y hy => (hj y hy).resolve hd hD hH hε hc hp

end AH.Census.Group.Heat.Motion
