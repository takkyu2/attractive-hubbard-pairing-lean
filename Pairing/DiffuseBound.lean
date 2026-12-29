module

public import Pairing.SmearedSource
public import Pairing.Measurement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A two-time bound, with coincident endpoints allowed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Supply
open GibbsTrace

variable {X I : Type} [Fintype X] {k : ℕ}


variable {p : Fin k → X → ℝ} {A : Op X} {r β s : ℝ}

def Sparse (p : Fin k → X → ℝ) (A : Op X) (β r : ℝ) : Prop :=
  ∑ a, Gibbs A β a a * Real.exp (2 * (hits p a / r)) ≤ Real.exp (2*k)

theorem second_le (ha : A.IsSymm) (hp : ∀ i x, 0 ≤ p i x) (hr : 0 < r)
    (he : Sparse p A β r) :
    ev A β (secondOp (law p) source * secondOp (law p) source) ≤ (r^k)^2 := by
  rw [second_source,diagonal_mul_diagonal,ev,trace]
  let C := (r^k)^2 / Real.exp (2*(k:ℝ))
  have hc : 0 ≤ C := by unfold C; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left he hc).trans_eq
    (div_mul_cancel₀ _ (Real.exp_pos _).ne'))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [diag_apply,mul_diagonal,← sq,mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (Swarm.prob_nn β ha _)
  apply (pow_le_pow_left₀ (weight_le hp a).1 (weight_exp hp hr a) 2).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,mul_sub,Real.exp_sub]
  unfold C
  ring

theorem diffuse_bound (ha : A.IsSymm) (hp : ∀ i x, 0 ≤ p i x)
    (hm : ∀ i, ∑ x, p i x ≤ 1) (hr : 0 < r) (he : Sparse p A β r)
    (hs : s ∈ Set.Icc 0 (β/2)) :
    ∑ x, law p x * ∑ y, law p y * twoTime A β (source x)ᵀ (source y) s ≤ 2*r^k := by
  have h := second_le ha hp hr he
  rw [← mean_readout]
  apply mean_strip ha (law_nn hp) (law_sub hp hm) (by positivity) _ h hs
  have hc := ev_CS ha β 1 (secondOp (law p) source)
  rw [transpose_one,one_mul,one_mul,ev_one ha,one_mul,secondOp_symm] at hc
  exact le_of_sq_le_sq (hc.trans h) (by positivity)

variable [AddCommGroup X] [Fintype I] {δ : I → X} {t U μ : ℝ}

theorem dominated (hU : 0 ≤ U) (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (hr : 0 < r) (he : Sparse p (H δ t U μ) β r) (hs : s ∈ Set.Icc 0 (β/2))
    {F : (Fin k → X) → (Fin k → X) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x y, F x y ≤ B * law p x * law p y) :
    ∑ x, ∑ y, F x y * bridge δ t U μ β s x y ≤ B * (2*r^k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (diffuse_bound (H_symm ..) hp hm hr he hs) hB)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x y) (bridge_nn _ _ _ _ _ _ hU
    ⟨hs.1,by linarith only [hs.1,hs.2]⟩ ..)

end AH.Supply
