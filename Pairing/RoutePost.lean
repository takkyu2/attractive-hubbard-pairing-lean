module

public import Pairing.RouteRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Forward masses and their exact total in the shifted sector -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ}

open Tie (Window centers coeff)
variable {A W : Finset E} {k : ℕ} {δ : ℝ} {M L : Map n u v a b}

variable {z w : E → ℤ}

def mail (M : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (t : E → ℤ) :=
  M.route (high A N k t)

def issued (M : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (D : V → ℝ) :=
  (sector u v N D).filter fun t => M.ok (high A N k t)

def byPost (M : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (D : V → ℝ)
    (w : E → ℤ) :=
  (issued M A N k D).filter fun t => t + mail M A N k t = w

def received (M : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (D : V → ℝ)
    (w : E → ℤ) := ∑ t ∈ byPost M A N k D w, amount N t

theorem issued_iff : t ∈ issued M A N k D ↔ t ∈ sector u v N D ∧ M.ok (high A N k t) :=
  mem_filter

theorem byPost_iff : t ∈ byPost M A N k D w ↔
    t ∈ issued M A N k D ∧ t + mail M A N k t = w := mem_filter

theorem delivered (hm : covers M A) (ht : t ∈ issued M A N k D) :
    Sent M A N k t (mail M A N k t) :=
  ⟨hm,(issued_iff.mp ht).2,rfl⟩

theorem total_received (hm : covers M A) (N : E → ℕ) (k : ℕ) (D : V → ℝ) :
    ∑ w ∈ sector u v N (D+delta a b), received M A N k D w =
      ∑ t ∈ issued M A N k D, amount N t := by
  simp only [received,byPost,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hh := (delivered hm ht).forward (issued_iff.mp ht).1
  simp [hh]

def booked (M L : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ)
    (D : V → ℝ) (w : E → ℤ) :=
  byPost M A N k D w ×ˢ byPost L A N k D w

theorem received_mul (M L : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ)
    (D : V → ℝ) (w : E → ℤ) :
    received M A N k D w * received L A N k D w / amount N w =
      ∑ j ∈ booked M L A N k D w, amount N j.1 * amount N j.2 / amount N w := by
  simp only [div_eq_mul_inv,← sum_mul]
  rw [received,received,booked,sum_product]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]

end AH.Route
