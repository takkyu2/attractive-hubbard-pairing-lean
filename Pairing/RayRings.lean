module

public import Pairing.RayAirtight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A summable majorant for shells of the product of time and space -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

def budget := (65:ℝ)^5 * 2 * ∑' k : ℕ, (k:ℝ)^5 * (1/2:ℝ)^k

theorem budget_nn : 0 ≤ budget := by
  unfold budget
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity))

theorem shells {D : Finset Ω} (length : Ω → ℕ)
    (h : ∀ r : ℕ, (D.filter fun z => length z ≤ r).card ≤ (2*r+1)^5) :
    ∑ z ∈ D, fade (length z) ≤ budget := by
  let R := D.sup length
  have hr (z) (hz : z ∈ D) : length z / 32 ∈ range (R+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (le_sup hz)))
  rw [← sum_fiberwise_of_maps_to hr]
  have he (k) (_ : k ∈ range (R+1)) :
      ∑ z ∈ D.filter (fun z => length z/32 = k), fade (length z) ≤
        65^5 * 2 * (((k+1:ℕ):ℝ)^5 * (1/2:ℝ)^(k+1)) := by
    let A := D.filter (fun z => length z/32 = k)
    have hs : A ⊆ D.filter (fun z => length z ≤ 32*(k+1)) := by
      intro z hz
      obtain ⟨hz,hk⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,by omega⟩
    have hc : A.card ≤ (65*(k+1))^5 :=
      ((card_le_card hs).trans (h _)).trans (Nat.pow_le_pow_left (by omega) _)
    have hc' : (A.card:ℝ) ≤ (65*((k+1:ℕ):ℝ))^5 := by exact_mod_cast hc
    rw [sum_congr rfl (g := fun _ => (1/2:ℝ)^k)
      (fun z hz => by rw [fade,(mem_filter.mp hz).2]),sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_
    rw [mul_pow,pow_succ (1/2:ℝ)]
    ring
  have ht := summable_pow_mul_geometric_of_norm_lt_one 5 (r := (1/2:ℝ)) (by norm_num)
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,budget]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (ht.sum_le_tsum (range (R+1+1)) (fun _ _ => by positivity))
  rw [sum_range_succ' (fun k : ℕ => (k:ℝ)^5 * (1/2:ℝ)^k)]
  exact le_add_of_nonneg_right (by positivity)

end AH.Cubic.RayPath
