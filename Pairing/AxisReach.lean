module

public import Pairing.AxisVote
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A short lift selects a unique displacement on a nonuniform mesh -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Assigned
open Function QXY.Ray Label

variable {I Y E C : Type} [Fintype I] [Fintype E] [Fintype Y]
  {u v : E → C} {p : Bool → C} {d : Y → C} {a : I → Tag Y E C}
  {r r' : I ≃ Y} {b b' : I → Bool} {N : ℕ}
  {f : Y → ℤ} {s : E → ℤ} {g : C → ℤ} {l : Tag Y E C}
  {y y' : Y} {z z' : Bool}

omit [Fintype E] [Fintype Y] in
theorem Chart.at_cell (h : Chart u v d N f g s) (p : Bool → C)
    (l : Tag Y E C) : ∃ b : ℤ, ∀ y z, accepts d y (ask u v p none z l) →
      4 * |f y + N * addend s (edge l) z - b| ≤ (N:ℤ) := by
  rcases l with w|(c|(w|e))
  · refine ⟨f w,fun y z hy => ?_⟩
    change w = y at hy
    subst y; simp [edge,addend]
  · refine ⟨g c,fun y z hy => ?_⟩
    change c = d y at hy
    have hh := h.close y
    unfold small at hh
    rw [hy]
    simp only [edge,addend,Option.elim_none,ite_self,mul_zero,add_zero]
    omega
  · refine ⟨g (p w),fun y z hy => ?_⟩
    change p w = d y at hy
    have hh := h.close y
    unfold small at hh
    rw [hy]
    simp only [edge,addend,Option.elim_none,ite_self,mul_zero,add_zero]
    omega
  refine ⟨g (u e),fun y z hy => ?_⟩
  have hh := h.close y
  have he := h.span e
  unfold small at hh he
  cases z
  · change u e = d y at hy
    rw [hy]
    simp only [edge,addend,ite_false,Bool.false_eq_true,mul_zero,add_zero]
    omega
  change v e = d y at hy
  rw [← hy] at hh
  simp only [edge,addend,Option.elim_some,ite_true]
  have bf (x : ℤ) : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp le_rfl
  have := bf (f y - g (v e))
  have ha := bf (g (v e) - g (u e) + N * s e)
  rw [show (4:ℤ)*|f y + N * s e - g (u e)| = |4*(f y+N*s e-g (u e))| by rw [abs_mul]; norm_num,abs_le]
  omega

structure From (N : ℕ) (x y Δ : ℤ) : Prop where
  short : small N Δ
  dest : (Δ : ZMod N) = (y : ZMod N) - x

omit [Fintype E] [Fintype Y] in
theorem Chart.compare (h : Chart u v d N f g s) (hn : 0 < N)
    {x Δ Δ' : ℤ}
    (hy : accepts d y (ask u v p none z l)) (hy' : accepts d y' (ask u v p none z' l))
    (ha : From N x (f y) Δ) (hb : From N x (f y') Δ') :
    Δ - f y - N * addend s (edge l) z = Δ' - f y' - N * addend s (edge l) z' := by
  obtain ⟨m,hm⟩ := h.at_cell p l
  have h₁ := hm y z hy
  have h₂ := hm y' z' hy'
  have h₃ := ha.short
  have h₄ := hb.short
  unfold small at h₃ h₄
  have bf (x : ℤ) : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp le_rfl
  have hd := bf Δ
  have he := bf Δ'
  have hf := bf (f y + N * addend s (edge l) z - m)
  have hg := bf (f y' + N * addend s (edge l) z' - m)
  apply sub_eq_zero.mp
  apply Census.Group.Heat.Motion.short_int (L := N)
  · exact_mod_cast (show |Δ - f y - N * addend s (edge l) z -
        (Δ' - f y' - N * addend s (edge l) z')| < (N:ℤ) by rw [abs_lt]; omega)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,
    sub_zero,ha.dest,hb.dest]
  ring

end AH.Assigned
