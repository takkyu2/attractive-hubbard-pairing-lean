module

public import Pairing.Tiling
public import Pairing.AnglePatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The interior plateau contains a full box of the requested width -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral Split GibbsTrace

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {n w : ℕ} [NeZero n] [NeZero w] {δ : I → X} (g : Grid δ n)

def core (I : Type) : Box I 4 := fun _ => ⟨1,by decide⟩

omit [NeZero n] in
theorem full_depth (hw : 4*w ≤ n) (z : Torus I w) :
    depth w (castBox n (pack (core I,z))) = w := by
  have h (i : I) : margin w (castBox n (pack (core I,z)) i) = w := by
    rw [margin,castBox_val hw,packed_val,show (core I i).val = 1 from rfl,mul_one]
    change min w (min ((z i).val+w) (4*w-1-((z i).val+w))) = w
    have := (z i).val_lt
    omega
  exact le_antisymm ((depth_le _ (Classical.arbitrary I)).trans_eq (h _))
    (le_inf' _ _ fun i _ => (h i).ge)

omit [NeZero n] in
theorem full (hw : 4*w ≤ n) (x : X) (z : Torus I w) :
    sink g w x (box g (4*w) x (pack (core I,z))) = 1 := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  rw [sink,angle,coord_box,full_depth hw,
    show Real.pi/(2*w)*w = Real.pi/2 by field_simp,Real.sin_pi_div_two]

variable [Fintype X] {A : Op X}

omit [NeZero n] in
theorem core_le (hw : 4*w ≤ n) (x : X) (ha : A.IsSymm) (β : ℝ) :
    mass g w (pop A β) (x+g.lay (step n w (core I))) ≤
      ev A β (content (box g (4*w) x) (sink g w x)) := by
  let F (y : Torus I (4*w)) := (sink g w x (box g (4*w) x y))^2 * pop A β (box g (4*w) x y)
  have hf (y : Torus I (4*w)) : 0 ≤ F y := mul_nonneg (sq_nonneg _) (pop_nn ha β _)
  have he (z : Torus I w) : F (pack (core I,z)) =
      pop A β (box g w (x+g.lay (step n w (core I))) z) := by
    unfold F
    rw [full g hw,box_pack,one_pow,one_mul]
  have hl : ∑ z, F (pack (core I,z)) ≤ ∑ y, F y := by
    rw [← Equiv.sum_comp (tiles I 4 w) F,Fintype.sum_prod_type]
    simp only [tiles,Equiv.coe_fn_mk]
    exact single_le_sum (f := fun d : Box I 4 => ∑ z : Torus I w, F (pack (d,z)))
      (fun d _ => sum_nonneg (fun z _ => hf (pack (d,z)))) (mem_univ (core I))
  simp only [he] at hl
  simp only [content,ev_sum,ev_smul]
  exact hl

omit [NeZero n] [Nonempty I] in
theorem charge_sum (hw : 4*w ≤ n) (x : X) (F : X → ℝ) :
    (∑ z, charge g w x z * F z) = 8/(w:ℝ)^2 * mass g (4*w) F x := by
  simp only [charge,ite_mul,zero_mul]
  rw [Block.range_sum (box_inj g hw x) (fun z => 8/(w:ℝ)^2 * F z),
    ← Finset.mul_sum,mass]

end AH.Cell
