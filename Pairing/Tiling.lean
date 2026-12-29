module

public import Pairing.BoxMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subdivision into equal translated cells -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral

variable {I : Type} {n w k : ℕ} [NeZero w] [NeZero k]

def step (n w : ℕ) (d : Box I k) : Torus I n := fun i => (((d i).val * w : ℕ) : ZMod n)
def pack (z : Box I k × Torus I w) : Torus I (k*w) := fun i =>
  (((z.2 i).val + w * (z.1 i).val : ℕ) : ZMod (k*w))
def chunk (z : Torus I (k*w)) : Box I k × Torus I w :=
  (fun i => ⟨(z i).val / w, (Nat.div_lt_iff_lt_mul (NeZero.pos w)).mpr (z i).val_lt⟩,
    fun i => ((z i).val : ZMod w))

omit [NeZero k] in
theorem packed_val (z : Box I k × Torus I w) (i : I) :
    (pack z i).val = (z.2 i).val + w * (z.1 i).val := by
  have hw := (z.2 i).val_lt
  have hk := Nat.mul_le_mul_left w (z.1 i).isLt
  rw [Nat.mul_succ,Nat.mul_comm w k] at hk
  exact ZMod.val_natCast_of_lt (by omega : (z.2 i).val + w*(z.1 i).val < k*w)

theorem pack_chunk (z : Torus I (k*w)) : pack (chunk z) = z := by
  funext i
  apply ZMod.val_injective
  simp only [packed_val,chunk,ZMod.val_natCast,Nat.mod_add_div]

theorem chunk_pack (z : Box I k × Torus I w) : chunk (pack z) = z := by
  apply Prod.ext
  · funext i
    apply Fin.ext
    simp only [chunk,packed_val,Nat.add_mul_div_left _ _ (NeZero.pos w),
      Nat.div_eq_of_lt (z.2 i).val_lt,zero_add]
  funext i
  apply ZMod.val_injective
  simp only [chunk,packed_val,ZMod.val_natCast,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (z.2 i).val_lt]

def tiles (I : Type) (k w : ℕ) [NeZero k] [NeZero w] :
    (Box I k × Torus I w) ≃ Torus I (k*w) :=
  ⟨pack,chunk,chunk_pack,pack_chunk⟩

variable {X : Type} [AddCommGroup X] [NeZero n] {δ : I → X} (g : Grid δ n)

omit [NeZero n] [NeZero k] in
theorem box_pack (x : X) (d : Box I k) (u : Torus I w) :
    box g (k*w) x (pack (d,u)) = box g w (x+g.lay (step n w d)) u := by
  have h : castBox n (pack (d,u)) = step n w d + castBox n u := by
    funext i
    simp only [castBox,packed_val,step,Pi.add_apply,Nat.cast_add,Nat.mul_comm w,add_comm]
  rw [box,box,h,map_add,add_assoc]

variable [Fintype I]

def mass (m : ℕ) [NeZero m] (F : X → ℝ) (x : X) := ∑ z, F (box g m x z)

omit [NeZero n] in
theorem subdivision (F : X → ℝ) (x : X) :
    mass g (k*w) F x = ∑ d : Box I k, mass g w F (x+g.lay (step n w d)) := by
  rw [mass,← Equiv.sum_comp (tiles I k w),Fintype.sum_prod_type]
  simp only [tiles,Equiv.coe_fn_mk,box_pack,mass]

omit [NeZero n] in
theorem enclose (F : X → ℝ) (x : X) {v : ℝ} (h : ∀ z, mass g w F z ≤ v) :
    mass g (k*w) F x ≤ (k:ℝ)^Fintype.card I*v := by
  rw [subdivision]
  exact (sum_le_sum (fun _ _ => h _)).trans_eq (by simp [Box])

end AH.Cell
