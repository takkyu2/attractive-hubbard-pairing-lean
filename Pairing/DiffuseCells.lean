module

public import Pairing.DiffuseBound
public import Pairing.CellPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translated cells imply a joint upper bound on a two-time cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Supply
open GibbsTrace Spectral Cell Swarm

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {n w k : ℕ} [NeZero w] {g : Grid δ n}
  {A : Op X} {ρ β r : ℝ} {S : Finset X} {d : X → ℝ} {p : Fin k → X → ℝ}


def reach (p : Fin k → X → ℝ) (x : X) := ∑ i, p i x

structure Spread (g : Grid δ n) (w : ℕ) (ρ r : ℝ) (p : Fin k → X → ℝ)
    (S : Finset X) (d : X → ℝ) : Prop where
  pos : ∀ z ∈ S, 0 ≤ d z
  cap : ∀ z ∈ S, ∑ y ∈ S.filter (clash g w z), d y ≤ 1
  cover : ∀ x, 2 * (reach p x/r) ≤ ∑ z ∈ S, if Covers g w z x then d z else 0
  total : (∑ z ∈ S, d z)*(10^11*(ρ*(4*(w:ℝ))^Fintype.card I)) ≤ 2*k

omit [AddCommGroup X] in
theorem hits_eq (a : Fock X) (p : Fin k → X → ℝ) :
    hits p a = ∑ x, reach p x * bit a.1 x := by
  simp only [hits,reach,Finset.sum_mul]
  rw [sum_comm]

theorem Spread.test (h : Spread g w ρ r p S d) (hw : 4*w ≤ n) (a : Fock X) :
    2*(hits p a/r) ≤ ∑ z ∈ S, d z * observed g w a z := by
  rw [hits_eq,Finset.sum_div,Finset.mul_sum,observed_sum hw]
  apply sum_le_sum
  intro x _
  rw [mul_div_right_comm,← mul_assoc]
  have hs : 0 ≤ ∑ z ∈ S, if Covers g w z x then d z else 0 :=
    sum_nonneg fun z hz => by split; exact h.pos z hz; exact le_rfl
  exact mul_le_mul (h.cover x) (le_add_of_nonneg_right (bit_nn a.2 x)) (bit_nn _ _) hs

theorem Spread.sparse (h : Spread g w ρ r p S d) (hw : 4*w ≤ n)
    (ha : A.IsSymm) (hl : Law g w ρ β A) :
    Sparse p A β r := by
  apply le_trans _ ((hl.fractional ha hw (greedy h.pos h.cap)).trans
    (Real.exp_le_exp.mpr h.total))
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (h.test hw a)) (prob_nn β ha a)

theorem cut_price (h : Spread g w ρ r p S d) (hw : 4*w ≤ n)
    {s t U μ : ℝ} (hU : 0 ≤ U) (hl : Law g w ρ β (H δ t U μ))
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (hr : 0 < r) (hs : s ∈ Set.Icc 0 (β/2))
    {F : (Fin k → X) → (Fin k → X) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x y, F x y ≤ B * law p x * law p y) :
    ∑ x, ∑ y, F x y * bridge δ t U μ β s x y ≤ B * (2*r^k) :=
  dominated hU hp hm hr (h.sparse hw (H_symm ..) hl) hs hB hf

end AH.Supply
