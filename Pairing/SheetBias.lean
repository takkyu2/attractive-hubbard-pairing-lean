module

public import Pairing.SheetLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Arbitrary real offsets and the centered square of an integral winding -/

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

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

variable {B₀ C₀ : Field n → Prop} {γ : ℝ}

theorem cross_integer (u : Field n) (d : Bool) : ∃ j : ℤ, crossings n u d = (j:ℝ) := by
  change ∃ j : ℤ, periodSum n d (realFlow u) = j
  cases d
  · refine ⟨∑ y, u ((column n,y),false),?_⟩
    simp [periodSum,directed,QXY.Ray.flux,realFlow]
  refine ⟨∑ y, u ((y,column n),true),?_⟩
  simp [periodSum,directed,QXY.Ray.flux,realFlow,QXY.Dipole.flip]

theorem center_exists (b : ℝ) :
    ∃ j : ℤ, ∀ k : ℤ, (k:ℝ) ≠ j → 1 ≤ 4*(b+k)^2 := by
  by_cases h : ∃ j : ℤ, |b+j| < 1/2
  · obtain ⟨j,hj⟩ := h
    rw [abs_lt] at hj
    refine ⟨j,fun k hk => ?_⟩
    have hh : 1/2 ≤ |b+k| := by
      by_contra! hn
      rw [abs_lt] at hn
      have ha : (k:ℝ) < j+1 := by linarith
      have hb : (j:ℝ) < k+1 := by linarith
      have hc : k < j+1 := by exact_mod_cast ha
      have hd : j < k+1 := by exact_mod_cast hb
      exact hk (by rw [show k = j by omega])
    nlinarith [sq_abs (b+k)]
  push Not at h
  exact ⟨0,fun k _ => by nlinarith [h k,sq_abs (b+k)]⟩

def windMass (N : Bond n → ℕ) (D : Site n → ℝ) (d : Bool) (b : ℝ) :=
  ∑ t ∈ Tie.base N, Tie.weight Prod.fst tip N D t * (b + crossings n t d)^2

theorem loss (hr : Ready G γ) (D : Site n → ℝ) (d : Bool) (b : ℝ) :
    ∃ j : ℤ, (∑' r, portion G (missCut D d j) r) ≤ 4 * windMass G.n D d b := by
  obtain ⟨j,hj⟩ := center_exists b
  refine ⟨j,?_⟩
  have ht := (law (G := G) hr.positive D (fun y => (b+y d)^2)).mul_left 4
  refine hasSum_le (fun r => ?_) (hr.mass_part (missCut D d j)).sum.hasSum ht
  have hm := (hr.budget.weight hr.positive).nn r
  by_cases he : demand (value r) = D
  · change mass G r * bit (demand (value r) = D ∧ crossings n (value r) d ≠ j) ≤
      4*((if demand (value r) = D then mass G r else 0)*(b+crossings n (value r) d)^2)
    rw [ite_eq_left he,and_iff_right he,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hm
    obtain ⟨k,hk⟩ := cross_integer (value r) d
    rw [hk]
    by_cases he' : (k:ℝ) = j
    · rw [bit_false (not_not.mpr he')]; positivity
    rw [bit_true he']
    exact hj k he'
  unfold value at he
  simp [sector,portion,value,missCut,he,bit]

end AH.Park
