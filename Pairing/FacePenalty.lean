module

public import Pairing.FaceStamp
public import Pairing.ClockScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A microscopic readout window with exponentially small cost per site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}
local notation "j₃" => (Fintype.card J:ℝ)

def jumpFactor (u : ℝ) := Real.exp (60/u)
def readDelay (d u : ℝ) := (4+32768*d^3*(jumpFactor u)^2)⁻¹

local notation "k₀" => jumpFactor u
local notation "v₀" => Real.exp (-(30*j₃))

theorem factor_one (hu : 0 < u) : 1 ≤ k₀ := Real.one_le_exp (by positivity)

theorem delay_pos {d : ℝ} (hd : 0 ≤ d) (u : ℝ) : 0 < readDelay d u := by
  unfold readDelay; positivity

theorem enough (hu : 0 < u) (j : ℕ) (h : u*j₃ ≤ 2*(j:ℝ)) :
    1 ≤ v₀ * k₀^j := by
  rw [jumpFactor,← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff,
    ← mul_div_assoc,← sub_eq_neg_add,sub_nonneg,le_div_iff₀ hu]
  linarith only [h]

theorem bill [Nonempty J] {d τ : ℝ} (hd : 0 ≤ d)
    (ht : duration S τ ≤ readDelay d u) (hc : (border S).card ≤ 2) :
    v₀ * tax S J k₀ τ d ≤ Real.exp (-j₃) := by
  let W := 4+32768*d^3*k₀^2
  have hw : 0 < W := by unfold W; positivity
  have hm : W * duration S τ ≤ 1 := (mul_le_mul_of_nonneg_left ht hw.le).trans_eq
    (mul_inv_cancel₀ hw.ne')
  have he : clockCost k₀ (duration S τ) d j₃ ≤ Real.exp j₃ := by
    rw [clockCost,Real.exp_le_exp,mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hm
  have hj : 1 ≤ j₃ := by exact_mod_cast Fintype.card_pos (α := J)
  have hb : 1 ≤ 4*dimension J := by
    rw [state_size]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hx : dimension J ≤ Real.exp (3*j₃) := by
    rw [state_size,mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 3]) _
  have hy := (pow_le_pow_right₀ hb hc).trans (pow_le_pow_left₀ (zero_le_one.trans hb)
    (mul_le_mul (show 4 ≤ Real.exp 3 by linarith only [Real.add_one_le_exp 3])
      hx (by unfold dimension; positivity) (Real.exp_pos _).le) _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hx
    (mul_le_mul he hy (by unfold dimension; positivity) (Real.exp_pos _).le)
    (by unfold clockCost dimension; positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [hj]

end AH.Census.Face
