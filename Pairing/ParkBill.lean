module

public import Pairing.ParkCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Summing correction activities through one specified point -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

variable {γ q : ℝ}

theorem covered {I L : Type} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (U : Finset I) (V : Finset L)
    (A : L → Finset I) (h : ∀ i ∈ U, ∃ j ∈ V, i ∈ A j) :
    ∑ i ∈ U, f i ≤ ∑ j ∈ V, ∑ i ∈ A j, f i := by
  have he (j : L) : ∑ i ∈ A j, f i = ∑ i, if i ∈ A j then f i else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm]
  have hn (i : I) (j : L) : (0:ℝ) ≤ if i ∈ A j then f i else 0 :=
    ite_nonneg (hf i) le_rfl
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    fun i _ _ => sum_nonneg (fun j _ => hn i j))
  intro i hi
  obtain ⟨j,hj,hh⟩ := h i hi
  exact (ite_eq_left hh).ge.trans (single_le_sum (f := fun j =>
    if i ∈ A j then f i else 0) (fun k _ => hn i k) hj)

theorem geometric (hq : 0 ≤ q) (hq' : q ≤ 1/2) (r : ℕ) :
    ∑ j ∈ range r, q^(j+1) ≤ 2*q := by
  induction r with
  | zero => simp; positivity
  | succ r ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (_+1),← sum_mul,zero_add,pow_one]
    nlinarith [mul_le_mul_of_nonneg_right ih hq,mul_le_mul_of_nonneg_left hq' hq]

theorem single_size (h : 1296 * Real.exp (-γ) ≤ q) (x : Site n) (r : ℕ) :
    ∑ i ∈ based x r, Kit.penalty size γ i ≤ q^r := by
  have hs : ∑ i ∈ based x r, Kit.penalty size γ i =
      ∑ _i ∈ based x r, Real.exp (-γ)^r :=
    sum_congr rfl fun i hi => by rw [Kit.penalty,(based_iff.mp hi).2,
      mul_comm,Real.exp_nat_mul]
  rw [hs,sum_const,nsmul_eq_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h r)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast based_card x r

theorem single_site (h : 1296 * Real.exp (-γ) ≤ q) (hq : q ≤ 1/2)
    (hx : ∀ i ∈ J, x ∈ zone i) :
    ∑ i ∈ J, Kit.penalty size γ i ≤ 2*q := by
  have hq₀ : 0 ≤ q := (by positivity : 0 ≤ 1296 * Real.exp (-γ)).trans h
  refine (covered (Kit.penalty size γ) (fun _ => (Real.exp_pos _).le) J
    (range (Fintype.card (Site n))) (fun j => based x (j+1)) ?_).trans
      ((sum_le_sum fun j _ => single_size h x (j+1)).trans (geometric hq₀ hq _))
  intro i hi
  have hs := size_pos i
  have hs' := size_le i
  exact ⟨size i - 1,mem_range.mpr (by omega),based_iff.mpr ⟨hx i hi,by omega⟩⟩

end AH.Park
