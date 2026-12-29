module

public import Pairing.PassiveMap
public import Pairing.Vacuum
public import Pairing.PairAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Dividing a pair between two copies while retaining the physical single electrons -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open Effective Tensor Copy
variable {X Y : Type} [Fintype X] [Fintype Y]
  {x z : X} {y j : Y} (p q : ℝ)
local notation "L" => Tensor.left (Fock X) (Fock Y)
local notation "R" => Tensor.right (Fock X) (Fock Y)

def stay (x : X) (q : ℝ) : Op X := 1 + (q-1) • pair x x
def gate (x : X) (y : Y) (p q : ℝ) : Matrix2 X Y :=
  L (stay x q) + p • (L (b x) * R (b y)ᵀ)

theorem stay_t (x : X) : (stay x q)ᵀ = stay x q := by
  rw [stay,transpose_add,transpose_one,transpose_smul,pair_t]

theorem stay_square {p q : ℝ} (h : p^2+q^2 = 1) (x : X) :
    stay x q * stay x q + p^2 • pair x x = 1 := by
  have he : p^2 = 1 - q^2 := by linarith
  rw [he]
  simp only [stay,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,pair_sq]
  module

theorem b_stay (x : X) : b x * stay x q = q • b x := by
  rw [stay,Matrix.mul_add,mul_one,Matrix.mul_smul,b_d]; module

theorem stay_b (x : X) : stay x q * b x = b x := by
  rw [stay,Matrix.add_mul,one_mul,Matrix.smul_mul,d_b_zero,smul_zero,add_zero]

theorem comm_left {A : Op X} (h : Commute A (b x)) (k : Commute A (pair x x)) (y : Y) :
    Commute (L A) (gate x y p q) := by
  have hs := (Commute.one_right A).add_right (k.smul_right (q-1))
  exact (hs.map L).add_right (((h.map L).mul_right (commute ..)).smul_right _)

theorem comm_right {B : Op Y} (h : Commute B (b y)ᵀ) (x : X) :
    Commute (R B) (gate x y p q) :=
  (commute ..).symm.add_right (((commute ..).symm.mul_right (h.map R)).smul_right _)

theorem comm_right_b (h : j ≠ y) (x : X) :
    Commute (R (b j)) (gate x y p q) := comm_right p q (b_bt_comm h) x

theorem comm_left_b (h : z ≠ x) (y : Y) :
    Commute (L (b z)) (gate x y p q) :=
  comm_left p q (b_comm ..) (d_b_comm h.symm).symm y

theorem comm_left_s (x z : X) (y : Y) :
    Commute (L (mismatch z)) (gate x y p q) :=
  comm_left p q (even_b ..) ((even_bt ..).mul_right (even_b ..)) y

theorem comm_c (h : z ≠ x) (s : Bool) (y : Y) :
    Commute (L (c s z)) (gate x y p q) ∧ Commute (L (c s z)ᵀ) (gate x y p q) := by
  have hc := (b_c_comm x z s).symm
  have hd := (b_ct_comm h.symm s).symm
  have ht : Commute (c s z) (b x)ᵀ := by
    have he := congrArg Matrix.transpose hd.eq
    rw [transpose_mul,transpose_mul,transpose_transpose] at he
    exact he.symm
  have hu : Commute (c s z)ᵀ (b x)ᵀ := by
    have he := congrArg Matrix.transpose hc.eq
    rw [transpose_mul,transpose_mul] at he
    exact he.symm
  exact ⟨comm_left p q hc (ht.mul_right hc) y,comm_left p q hd (hu.mul_right hd) y⟩

theorem gate_drop (x : X) (y : Y) :
    gate x y p q * L (b x) = L (b x) := by
  rw [gate,Matrix.add_mul,← map_mul,stay_b,Matrix.smul_mul,Matrix.mul_assoc,
    ← (commute (b x) (b y)ᵀ).eq,← Matrix.mul_assoc,← map_mul,b_nil,map_zero,
    zero_mul,smul_zero,add_zero]

theorem gate_left (x : X) (y : Y) :
    L (b x) * gate x y p q = q • (gate x y p q * L (b x)) := by
  rw [gate_drop,gate,Matrix.mul_add,← map_mul,b_stay,map_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,← map_mul,b_nil,map_zero,zero_mul,smul_zero,add_zero]

end AH.Split
