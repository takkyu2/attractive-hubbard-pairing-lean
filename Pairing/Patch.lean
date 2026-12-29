module

public import Pairing.BlockMoment
public import Pairing.Shapes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A translated square subbox with explicitly counted wrap bonds
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Block
open Spectral Planar

variable {l n : ℕ}
def lift (n : ℕ) (u : Plane l) : Plane n := (u.1.val,u.2.val)
def patch (l : ℕ) (x : Plane n) (u : Plane l) := x + lift n u
def seam (u : Plane l) (j : Dir Bool) : ℝ :=
  (if coord j.1 u = 0 then 1 else 0) + (if coord j.1 u = -1 then 1 else 0)

theorem patch_inj (hw : side l ≤ side n) (x : Plane n) : Function.Injective (patch l x) := by
  intro a b h
  have e : lift n a = lift n b := add_left_cancel h
  have he (y z : Coord l) (hy : (y.val:Coord n) = (z.val:Coord n)) : y = z := by
    have h' := congrArg ZMod.val hy
    rw [ZMod.val_natCast_of_lt (y.val_lt.trans_le hw),ZMod.val_natCast_of_lt (z.val_lt.trans_le hw)] at h'
    exact ZMod.val_injective _ h'
  exact Prod.ext (he _ _ (congrArg Prod.fst e)) (he _ _ (congrArg Prod.snd e))

theorem seam_nn (u : Plane l) (j : Dir Bool) : 0 ≤ seam u j := by
  unfold seam; split_ifs <;> norm_num

theorem seam_sum (l : ℕ) (j : Dir Bool) : ∑ u : Plane l, seam u j = 2 * side l := by
  rcases j with ⟨i,b⟩
  rw [Fintype.sum_prod_type]
  cases i
  · rw [sum_comm]
    simp only [seam,coord,Bool.false_eq_true,↓reduceIte,sum_add_distrib,sum_ite_eq',mem_univ,
      sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  simp only [seam,coord,↓reduceIte,sum_add_distrib,sum_ite_eq',mem_univ,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul]
  ring

theorem seam_total (l : ℕ) : ∑ u : Plane l, ∑ j, seam u j = 8 * side l := by
  rw [sum_comm]
  simp only [seam_sum,sum_const,card_univ,dir_card,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  ring

theorem val_next {z : Coord l} (h : z ≠ -1) : (z+1).val = z.val+1 := by
  have e : z.val+1 ≠ side l := by
    intro he
    have hh : (z+1).val = (0:Coord l).val := by rw [plus_one_val,ite_eq_left he,ZMod.val_zero]
    exact h (eq_neg_of_add_eq_zero_left (ZMod.val_injective _ hh))
  rw [plus_one_val,ite_eq_right e]

theorem val_prev {z : Coord l} (h : z ≠ 0) : (z + (-1)).val + 1 = z.val := by
  have he : z + (-1) ≠ -1 := by simpa using h
  rw [← val_next he,neg_add_cancel_right]

theorem cast_next {z : Coord l} (h : z ≠ -1) :
    ((z+1).val : Coord n) = (z.val:Coord n)+1 := by rw [val_next h,Nat.cast_add,Nat.cast_one]

theorem cast_prev {z : Coord l} (h : z ≠ 0) :
    ((z+(-1)).val : Coord n) = (z.val:Coord n) + (-1) := by
  rw [← sub_eq_add_neg (z.val:Coord n) 1,eq_sub_iff_add_eq,← Nat.cast_one (R := Coord n),← Nat.cast_add,val_prev h]

theorem near_patch (x : Plane n) (u : Plane l) (j : Dir Bool)
    (h : seam u j < 1) :
    near (square n) (patch l x u) j = patch l x (near (square l) u j) := by
  have h0 : coord j.1 u ≠ 0 := by
    intro e; unfold seam at h; rw [ite_eq_left e] at h; split at h <;> linarith
  have h1 : coord j.1 u ≠ -1 := by
    intro e; unfold seam at h; rw [ite_eq_left e] at h; split at h <;> linarith
  rw [near,near,patch,patch,add_assoc]
  congr 1
  rcases j with ⟨i,b⟩
  cases i <;> cases b <;>
    simp only [coord,square,offset,Bool.false_eq_true,↓reduceIte,lift,Prod.fst_add,
      Prod.snd_add,Prod.fst_neg,Prod.snd_neg,add_zero,neg_zero] at h0 h1 ⊢ <;>
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,add_zero,neg_zero] <;>
    first | exact (cast_next h1).symm | exact (cast_prev h0).symm

theorem forward_patch (x : Plane n) (u : Plane l) (i : Bool) (h : seam u (i,false) < 1) :
    patch l x u + square n i = patch l x (u + square l i) :=
  near_patch x u (i,false) h

theorem card_plane (l : ℕ) : Fintype.card (Plane l) = side l ^ 2 := card_site _

theorem patch_radius (n : ℕ) (u : Plane l) : R (lift n u) ≤ side l := by
  have he (a : Coord l) : rad (a.val:Coord n) ≤ side l :=
    (min_le_left ..).trans (by rw [ZMod.val_natCast]; exact (Nat.mod_le ..).trans a.val_lt.le)
  exact max_le (he _) (he _)

end AH.Block
