module

public import Pairing.SlabWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pathwise control of the total jump count and unmatched time, restricted to the windows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (δ : I → X) {n : ℕ} (S : Finset (Coord n)) {a k : ℝ}

def number (z : State J n) := (S.filter fun i => z (i-1) ≠ z i).card

def integral (z : State J n) :=
  ∑ i ∈ S, dt (side n)*(((odd (z (i-1))).card : ℝ)+(odd (z i)).card)/2

theorem boost_eq (a k : ℝ) (z : State J n) :
    boost S a k z = Real.exp (a/4*integral S z) * k^number S z := by
  have h (i : Coord n) : (if z (i-1) = z i then (1:ℝ) else k) =
      if z (i-1) ≠ z i then k else 1 := by split <;> simp [*]
  simp only [boost,tiltAt,prod_ite_mem,univ_inter,prod_mul_distrib,h,← prod_filter,
    prod_const,number,half,← Real.exp_sum,← Real.exp_add]
  rw [integral,Finset.mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by ring

theorem boost_ge (z : State J n) (ha : 0 ≤ a) (hk : 1 ≤ k) : 1 ≤ boost S a k z := by
  rw [boost_eq]
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hk)
  exact Real.one_le_exp_iff.mpr (by unfold integral dt; positivity)

theorem clocks_one (z : State J n) (ha : 0 ≤ a) : ∑ R, clocks S a z R = 1 := by
  have he (i : Coord n) : ∑ p, weightAt S (z (i-1)) a (dt (side n)) i p = 1 := by
    by_cases hi : i ∈ S
    · simp only [hi,weightAt,ite_true]; exact tick_one _ ha (by unfold dt; positivity)
    simp [weightAt,hi]
  unfold clocks
  rw [← Fintype.prod_sum]
  simp only [he,prod_const_one]

def excess (a k d : ℝ) (R : Tape n J) : ℝ :=
  if ∃ z, legal e δ S z R ∧ boost S a k z < d then 0 else 1

variable {δ} {t U μ β ε : ℝ}

theorem excess_bound (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hk : 1 ≤ k)
    (hcold : 2048*(Fintype.card I:ℝ)^2*k*t ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (d : ℝ),
      N = side n → side n = m+m → 0 < d →
      sample e S δ t U μ β i (excess e δ S (β*U/2) k d) ≤ (2*Z δ t U μ β) *
        (d⁻¹ * tax S J k (β*scale t U) (Fintype.card I)) + ε := by
  filter_upwards [on_paths e i hs ht hU hμ hβ hk hcold hε] with N h n m S d hn hm hd
  apply h n m S _ _ (fun z _ => d⁻¹ * boost S (β*U/2) k z) hn hm (by positivity)
  · intro R; unfold excess; split <;> simp
  · intro R; unfold excess; split <;> simp
  · intro z R hz
    unfold excess
    split
    · exact mul_nonneg (by positivity) (boost_nn _ _ _ (zero_le_one.trans hk))
    rename_i he
    rw [le_inv_mul_iff₀ hd,mul_one]
    exact le_of_not_gt fun h => he ⟨z,hz,h⟩
  intro z
  rw [← Finset.mul_sum,clocks_one _ _ (by positivity),mul_one]

end AH.Census
