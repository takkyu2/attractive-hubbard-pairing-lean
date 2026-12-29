module

public import Pairing.PatchGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Smoothing the test field

A bound on the total hopping in each translated box controls a weighted
Dirichlet form. Average the test field, then apply Cauchy before summing.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Block

variable {X Y I : Type} [AddCommGroup X] [Fintype Y] [Nonempty Y]
  (δ : I → X) (e : Y → X) (v : X → ℝ)
local notation "V" => (Fintype.card Y:ℝ)

def smooth (e : Y → X) (v : X → ℝ) (x : X) : ℝ := (∑ i, v (x-e i)) / V

theorem smooth_plateau (x : X) (q : ℝ) (h : ∀ i, v (x-e i) = q) :
    smooth e v x = q := by
  simp only [smooth,h,sum_const,nsmul_eq_mul,card_univ]
  field_simp

omit [Nonempty Y] in
theorem smooth_grad (a : Arc X I) :
    grad δ (smooth e v) a = (∑ i, grad δ v (moveOrigin (e i) a)) / V := by
  simp_rw [← grad_origin]
  rw [grad,smooth,smooth,← sub_div,← sum_sub_distrib]; rfl

theorem smooth_small {u : ℝ} (h : ∀ a, |grad δ v a| ≤ u) (a : Arc X I) :
    |grad δ (smooth e v) a| ≤ u := by
  have hp : 0 < V := by positivity
  rw [smooth_grad,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_comm u] using
    sum_le_sum (s := univ) fun i _ => h (moveOrigin (e i) a)

theorem smooth_jensen (a : Arc X I) :
    V * grad δ (smooth e v) a ^ 2 ≤ ∑ i, grad δ v (moveOrigin (e i) a) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1:ℝ))
    (fun i => grad δ v (moveOrigin (e i) a))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [smooth_grad]
  have hp : 0 < V := by positivity
  field_simp
  linarith only [h]

theorem dst_move (a : Arc X I) (z : X) : dst δ (moveOrigin z a) + z = dst δ a := by
  rcases a with ⟨⟨x,i⟩,b⟩
  change dst δ ((x-z,i),b) + z = _
  cases b <;> simp [dst]
  rw [add_right_comm,sub_add_cancel]

variable [Fintype X] [Fintype I] (p : X → ℝ)

theorem weight_move (z : X) :
    (∑ a, p (dst δ a) * grad δ v (moveOrigin z a)^2) =
    ∑ a, p (dst δ a+z) * grad δ v a^2 := by
  rw [← Equiv.sum_comp (moveOrigin z) (fun a => p (dst δ a+z) * grad δ v a^2)]
  simp only [dst_move]

theorem weighted {r : ℝ} (hp : ∀ x, 0 ≤ p x) (h : ∀ z, (∑ i, p (z+e i)) ≤ r*V) :
    (∑ a, p (dst δ a) * grad δ (smooth e v) a^2) ≤ r * Dirichlet δ v := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < V)
  have he := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (smooth_jensen δ e v a) (hp (dst δ a))
  simp only [mul_left_comm _ V, ← Finset.mul_sum] at he
  apply he.trans
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp_rw [weight_move δ v p]
  rw [sum_comm,Dirichlet,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (h (dst δ a)) (sq_nonneg (grad δ v a))]

end AH.Block
