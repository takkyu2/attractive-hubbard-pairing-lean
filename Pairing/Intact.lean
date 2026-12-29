module

public import Pairing.ManyLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Probe right after a step, retaining every pin and the full background -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wire.Many
open Records

variable {n l : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
  {b C : ℝ} (M : Finset (Coord n)) (A : Coord n → Op X)

def intact (S : Mark X → Op X) (k : Coord n) (i : Mark X) :=
  S i * (if k ∈ M then A k else 1)

def full (S : Mark X → Op X) :=
  ∑ T : Tape n X, |(cycleProd (fun k => intact M A S k (T k))).trace|

def blank (i : Mark X) : Op X := if i = none then 1 else 0

def extra (S : Mark X → Op X) (C : ℝ) := (∑ i, ‖S i - blank i‖) * C

def increment (S T : Mark X → Op X) (C : ℝ) (k : Coord n) :=
  (∑ i, ‖S i - T i‖) + if k ∈ M then extra S C else 0

variable {S T : Mark X → Op X}

omit [AddCommGroup X] in
theorem probe_error (hA : ∀ k ∈ M, ‖A k‖ ≤ C) (k : Coord n) :
    ∑ i, ‖intact M A S k i - place M A T k i‖ ≤ increment M S T C k := by
  by_cases h : k ∈ M
  · rw [increment,ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [extra,Finset.sum_mul]
    apply sum_le_sum
    intro i _
    have he : intact M A S k i - place M A T k i = (S i - blank i) * A k := by
      cases i <;> simp [intact,place,h,blank,Matrix.sub_mul]
    rw [he]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hA k h) (norm_nonneg _))
  simp [increment,intact,place,h]

omit [AddCommGroup X] in
theorem full_error (hb : 0 ≤ b) (hC : 1 ≤ C) (hA : ∀ k ∈ M, ‖A k‖ ≤ C)
    (hl : M.card ≤ l) (hs : ∑ i, ‖S i‖ ≤ 1+b/(side n:ℝ)) (ht : ∑ i, ‖T i‖ ≤ 1+b/(side n:ℝ)) :
    full M A S ≤ total M A T + ((side n:ℝ)*(∑ i, ‖S i-T i‖) + (l:ℝ)*extra S C) *
      (traceNorm (Fock X) * (Real.exp b * C^l)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hx : 0 ≤ extra S C := by unfold extra; positivity
  have hi (k : Coord n) : ∑ i, ‖intact M A S k i‖ ≤ budget M b C k := by
    let D := if k ∈ M then A k else (1 : Op X)
    have hv : ‖D‖ ≤ if k ∈ M then C else 1 := by unfold D; split <;> simp [*]
    refine le_trans ?_ (mul_le_mul hs hv (norm_nonneg _) (by positivity))
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ => norm_mul_le ..
  have he := trace_error_sum (intact M A S) (place M A T) (budget M b C)
    (d := increment M S T C) (budget_one M hb hC) hi (norm_step M A hb hA ht)
    (fun k => by unfold increment; split <;> positivity) (probe_error M A hA)
  refine he.trans (add_le_add le_rfl ?_)
  have hc' : Fintype.card (Coord n) = side n := ZMod.card _
  simp only [increment,sum_add_distrib,sum_const,card_univ,hc',nsmul_eq_mul,
    sum_ite_mem,univ_inter]
  rw [mul_left_comm]
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hx))
    (mul_le_mul_of_nonneg_left (budget_prod M hb hC hl) traceNorm_pos.le)
    (mul_nonneg traceNorm_pos.le (prod_nonneg fun k _ => zero_le_one.trans (budget_one M hb hC k)))
    (by positivity)

end AH.Wire.Many
