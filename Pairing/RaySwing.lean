module

public import Pairing.RayDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A completed block translates the transverse coordinate by exactly one digit -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

namespace Block
variable (h : Block w i b s t) (o : Sample w) (x x' : Color i) (d : Bool)

theorem inside_speed (hr : r ∈ Ico (b*16^i) ((b+1)*16^i)) :
    ∑ j ∈ range (w+1), (speed (h.write o x) d j r - speed (h.write o x') d j r) =
      ((x d).val - ((x' d).val:ℝ)) / 16^i := by
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le h.scale))]
  · unfold speed
    rw [(grid ..).mpr hr,h.same,h.same,sub_div]
  intro j _ hj
  unfold speed
  rw [h.other o x d (Or.inl hj),h.other o x' d (Or.inl hj),sub_self]

theorem difference :
    drift (h.write o x) d t - drift (h.write o x') d t =
      (x d).val - ((x' d).val:ℝ) := by
  let S := Ico (b*16^i) ((b+1)*16^i)
  have hs : S ⊆ range t :=
    fun _ hr => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hr).2 h.stop)
  unfold drift
  rw [← sum_sub_distrib,← sum_subset hs]
  · rw [sum_congr rfl (fun r hr => (sum_sub_distrib ..).symm.trans
        (h.inside_speed o x x' d hr)),sum_const,nsmul_eq_mul]
    have hc : S.card = 16^i := by simp [S,Nat.add_mul]
    rw [hc,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
  intro r _ hr
  rw [sub_eq_zero]
  exact sum_congr rfl fun j _ => (h.outside o x d hr j).trans (h.outside o x' d hr j).symm

end Block
end AH.Cubic.RayPath
