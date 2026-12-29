module

public import Pairing.SheetGain
import Mathlib.Tactic.Linarith

/-! # Finite summation over read sets without multiplicity in the target sector -/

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

theorem finite_series {E X : Type} {f : E → X → ℝ} {t : E → ℝ}
    (ha : ∀ e, HasSum (f e) (t e)) (S : Finset E) :
    HasSum (fun x => ∑ e ∈ S, f e x) (∑ e ∈ S, t e) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert e S he ih =>
    simp only [sum_insert he]
    exact (ha e).add ih

def used (m h : ℕ) (F : Finset (Bond n)) (A₀ : Field n → Prop) (u : Field n) :=
  A₀ u ∧ works m h F u

theorem sum_home (hw : Weight (onField M)) (m h : ℕ) (F : Finset (Bond n)) (A₀ : Field n → Prop)
    (f : Finset (Bond n) → ℝ) :
    HasSum (fun u => onField M u * bit (used m h F A₀ u) * f (readSet m h F u))
      (∑ R, f R * amount M (home m h F R A₀)) := by
  have ht := finite_series (fun R => ((hw.mask (home m h F R A₀)).sum.hasSum.mul_left (f R))) univ
  refine ht.congr_fun fun u => ?_
  rw [sum_eq_single_of_mem (readSet m h F u) (mem_univ _)]
  · simp only [home,used,and_true,mul_comm (f _)]
  intro R _ he
  rw [bit_false (show ¬home m h F R A₀ u from fun hh => he hh.2.2.symm),mul_zero,mul_zero]

theorem sum_away (hw : Weight (onField M)) {B₀ : Field n → Prop}
    (hb : ∀ R u, Leaf m h F R p A₀ k u → B₀ u) :
    ∑ R, amount M (away m h F R p A₀ k) ≤ amount M (used m h F B₀) := by
  have ht := finite_series (fun R => (hw.mask (away m h F R p A₀ k)).sum.hasSum) univ
  refine hasSum_le (fun u => ?_) ht (hw.mask (used m h F B₀)).sum.hasSum
  by_cases hh : ∃ R, away m h F R p A₀ k u
  · obtain ⟨R,hr⟩ := hh
    rw [sum_eq_single_of_mem R (mem_univ _)]
    · rw [bit_true hr,bit_true (show used m h F B₀ u from ⟨hb R _ hr.1,hr.2⟩)]
    intro S _ he
    rw [bit_false (show ¬away m h F S p A₀ k u from fun hs => he (hs.1.unique hr.1)),mul_zero]
  rw [sum_eq_zero (fun R _ => by rw [bit_false (show ¬away m h F R p A₀ k u from
    fun h' => hh ⟨_,h'⟩),mul_zero])]
  exact (hw.mask _).nn _

end AH.Park
