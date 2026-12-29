module

public import Pairing.OrderAdjacent
public import Pairing.UpperPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common physical restrictions for local coherence and the two long-range comparisons -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

structure Small (K ν : ℝ) : Prop where
  pos : 0 < ν
  tiny : ν ≤ 1/100000000000
  scale : 10^25 ≤ K
  size : (K+1)^2*ν ≤ 1

theorem small (hk : 10^25 ≤ K) : ∀ᶠ ν in 𝓝[>] (0:ℝ), Small K ν := by
  have hp : 0 < (K+1)^2 := by
    have : 0 < K := by linarith
    positivity
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0),
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000000)),
    nhdsWithin_le_nhds (ge_mem_nhds (by positivity : (0:ℝ) < 1/(K+1)^2))]
    with ν hv hh hs
  exact ⟨hv,hh,hk,by rw [mul_comm]; exact (le_div_iff₀ hp).mp hs⟩

theorem Small.base (h : Small K ν) : 4 ≤ K := by linarith only [h.scale]

theorem Small.target_pos (h : Small K ν) : 0 < target K ν :=
  mul_pos h.pos (zero_lt_one.trans_le (one_le_logCell h.base h.pos (by linarith only [h.tiny])))

def cutoff (ν ε : ℝ) := min ε (ν^2/1000000000000000)

theorem Small.positive (h : Small K ν) (he : 0 < ε) : 0 < cutoff ν ε :=
  lt_min he (div_pos (pow_pos h.pos _) (by norm_num))

theorem Small.region (h : Small K ν) (ht : 0 < t) (hu : 0 < U)
    (hs : t/U < cutoff ν ε) (hb : winter K ≤ ν*(β*AH.scale t U)) :
    Region t U ν β :=
  ⟨ht,hu,h.pos,by linarith only [h.tiny],(lt_min_iff.mp hs).2.le,
    le_trans (by norm_num) ((winter_base K).trans hb)⟩

def limitSize (ν : ℝ) (N : ℕ) := max N ⌈Real.sqrt (1/ν)⌉₊

theorem size_test {N : ℕ} (hl : limitSize ν N ≤ l) :
    N ≤ l ∧ Real.sqrt (1/ν) ≤ side l :=
  ⟨(le_max_left ..).trans hl,(Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_right ..).trans (hl.trans (Nat.le_add_right ..))))⟩

theorem macroscopic {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {δ : I → X}
    (h : ∀ x y, c ≤ G δ t U μ β x y) : c ≤ uniform δ t U μ β := by
  unfold uniform
  apply (le_div_iff₀ (by positivity)).mpr
  have he : c*(Fintype.card X:ℝ)^2 = ∑ _ : X, ∑ _ : X, c := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [he]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => h x y

end AH.Ordered
