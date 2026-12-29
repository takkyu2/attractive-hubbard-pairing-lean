module

public import Pairing.ScanRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging all new bonds of a negative cycle to large input entries -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

theorem expense_bound (hh : 0 < h) (u : Field n) (a : Turn n) :
    signed u a ≤ (h:ℤ) + h*(weight h u a.1:ℤ) := by
  apply (signed_le ..).trans
  have he := load_hi hh (u a.1)
  rw [Nat.mul_add,Nat.mul_one,add_comm] at he
  rw [abs_int,weight,← Int.natCast_mul,← Int.natCast_add]
  exact Int.ofNat_le.mpr he

theorem turn_cost (W : Finset (Turn n)) (f : Bond n → ℕ) :
    ∑ t ∈ W, f t.1 ≤ 2*∑ e ∈ foot W, f e := by
  have hs : W ⊆ foot W ×ˢ (univ : Finset Bool) :=
    fun a ha => mem_product.mpr ⟨mem_image.mpr ⟨_,ha,rfl⟩,mem_univ _⟩
  refine (sum_le_sum_of_subset hs).trans ?_
  rw [sum_product,mul_sum]
  exact sum_le_sum fun e _ => by rw [Fintype.sum_bool,two_mul]

theorem Debt.cost (hd : Debt (2*h) R u W) (hh : 0 < h) :
    (foot W \ R).card ≤ 2*∑ e ∈ foot W \ R, weight h u e := by
  have he := hd.excess
  rw [residual_flux,flux] at he
  have h₁ := sum_le_sum (s := loose W R) (fun a _ => expense_bound hh u a)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum] at h₁
  have h₂ : ((loose W R).card:ℤ) ≤ ((∑ a ∈ loose W R, weight h u a.1:ℕ):ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < (h:ℤ) by omega)
    push_cast
    push_cast at h₁ he
    linarith
  have h₃ : (loose W R).card ≤ ∑ a ∈ loose W R, weight h u a.1 := by exact_mod_cast h₂
  have h₄ := turn_cost (loose W R) (weight h u)
  rw [loose_cover] at h₄
  have h₅ := loose_size W R
  omega

end AH.Park
