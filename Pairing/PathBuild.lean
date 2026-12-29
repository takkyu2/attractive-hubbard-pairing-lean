module

public import Pairing.PathShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform entry bounds for the logarithmic and constant energy trials -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole

variable {n : ℕ}

theorem row_bound (n d : ℕ) (e : Bond n) : |row n d e| ≤ 1 := by
  unfold row bit
  split_ifs <;> norm_num

theorem loop_bound (n : ℕ) (i : Bool) (e : Bond n) : |loop n i e| ≤ 2 := by
  apply le_trans _ (show (1:ℝ) ≤ 2 by norm_num)
  cases i
  · exact row_bound n (side n) e
  exact row_bound n (side n) (e.1.swap,!e.2)

theorem thin_row (z : Coord n) :
    Short 0 (z,0) (6*logCost (rad z)) 1 := by
  by_cases he : z.val ≤ side n - z.val
  · rw [rad,min_eq_left he]
    exact ⟨row n z.val,fan n z.val,row_integer _ _,row_source _,fan_energy z.val_lt,row_bound _ _⟩
  have hz : z ≠ 0 := by intro h; simp [h] at he
  let _ : NeZero z := ⟨hz⟩
  have hh : Short 0 (-z,0) (6*logCost (-z).val) 1 :=
    ⟨row n (-z).val,fan n (-z).val,row_integer _ _,row_source _,fan_energy (-z).val_lt,row_bound _ _⟩
  rw [rad,min_eq_right (le_of_not_ge he),← ZMod.val_neg_of_ne_zero z]
  have hv := hh.reverse.translate (z,0)
  rw [show ((-z,0) : Site n) + (z,0) = 0 by ext <;> simp,zero_add] at hv
  exact hv

theorem thin_pair (x : Site n) : Short 0 x (24*logCost (R x)) 2 := by
  have h₁ := thin_row x.1
  have h₂ : Short (x.1,0) x (6*logCost (rad x.2)) 1 := by
    simpa using (thin_row x.2).reflect.translate (x.1,0)
  obtain ⟨P,f,hp,hs,he,ha⟩ := h₁.join h₂
  have hm := logCost_mono (le_max_left (rad x.1) (rad x.2))
  have hn := logCost_mono (le_max_right (rad x.1) (rad x.2))
  exact ⟨P,f,hp,hs,he.trans (by unfold R; linarith),fun e => (ha e).trans (by norm_num)⟩

theorem thin_path (x : Site n) : ∃ L : Path x, ∀ e, |L.P e| ≤ 2 := by
  obtain ⟨P,f,hp,hs,he,ha⟩ := thin_pair x
  have h : 0 < lengthCost x := mul_pos (by norm_num) (logCost_pos _)
  refine ⟨⟨P,hp,hs,⟨f,x,?_,h,?_⟩,rfl⟩,ha⟩
  · intro y hy hx
    rw [hs,unitAt,unitAt,bit_false hy,bit_false hx,sub_zero]
  exact (div_le_iff₀ h).mpr (by unfold lengthCost; linarith)

def thin (x : Site n) := (thin_path x).choose

theorem thin_bound (x : Site n) (e : Bond n) : |(thin x).P e| ≤ 2 :=
  (thin_path x).choose_spec e

end AH.Park
