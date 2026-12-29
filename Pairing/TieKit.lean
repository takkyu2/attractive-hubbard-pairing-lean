module

public import Pairing.TieDial
public import Pairing.PolyTail
public import Pairing.PolyLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Tests for corrected components and their cost under independent edge sampling -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

structure Kit (I E : Type) where
  ready : I → Finset E
  used : I → Finset E
  apart : I → I → Prop
  takes : I → (E → Off) → Prop
  consumes : ∀ i, (used i).Nonempty
  inside : ∀ i, used i ⊆ ready i
  sym : ∀ i j, apart i j → apart j i
  separate : ∀ i j, apart i j → Disjoint (ready i) (used j)
  reads : ∀ i x y, (∀ e ∈ used i, x e = y e) → (takes i x ↔ takes i y)

variable (G : Dial E) (K : Kit I E)

namespace Kit

def sample (t : E → ℤ) (i : I) (x : E → Off) :=
  if K.takes i x then ∏ e ∈ K.used i, G.charge e (t e) (x e) else 0

def square (S : Finset E) (x : E → Off) := ∑ e ∈ S, ((x e).2:ℝ)^2

omit [Fintype E] in
theorem local_sample (i : I) (t : E → ℤ) : Reads (K.used i) (K.sample G t i) := by
  intro x y h
  rw [sample,sample,K.reads i x y h]
  split
  · exact prod_congr rfl fun e he => congrArg _ (h e he)
  rfl

omit [Fintype E] in
theorem nonnegative (i : I) (t : E → ℤ) (x : E → Off) : 0 ≤ K.sample G t i x := by
  rw [sample]
  exact ite_nonneg (prod_nonneg fun _ _ => G.charge_nn ..) le_rfl

theorem pay_input (ht : t ∈ base G.n) (i : I) (x : E → Off) :
    K.sample G t i x ≤ Real.exp ((K.used i).card*G.unitCost - G.ζ/4*square (K.used i) x) := by
  rw [sample]
  split
  · have h := prod_le_prod₀ (s := K.used i) (fun e _ => G.charge_nn e (t e) (x e))
      (fun e _ => G.bound ht e (x e))
    rw [← Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
    exact h
  exact (Real.exp_pos _).le

theorem pays (ht : t ∈ base G.n) (i : I) :
    Pays G.baseline (K.sample G t i) (mean G.baseline (K.sample G t i)) := by
  refine G.law.bounded (K.nonnegative G i t) (b := Real.exp ((K.used i).card*G.unitCost))
    (fun x => (K.pay_input G ht i x).trans (Real.exp_le_exp.mpr (sub_le_self _ ?_)))
  exact mul_nonneg (div_nonneg G.hz.le (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _)

def system (t : E → ℤ) : Cluster.System I E where
  ready := K.ready
  used := K.used
  apart := K.apart
  amount i := mean G.baseline (K.sample G t i)
  nn i := tsum_nonneg fun x => mul_nonneg (G.law.weight x) (K.nonnegative G i t x)
  consumes := K.consumes
  inside := K.inside
  sym := K.sym
  separate := K.separate

end Kit
end AH.Tie
