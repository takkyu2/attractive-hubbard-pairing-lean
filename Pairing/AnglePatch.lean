module

public import Pairing.BoxMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth divider on every translate of an embedded box -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral Split
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {n w : ℕ} [NeZero n] [NeZero w] {δ : I → X} (g : Grid δ n)

def sink (w : ℕ) (x z : X) := Real.sin (angle w (coord g x z))
def residue (w : ℕ) (x z : X) := Real.cos (angle w (coord g x z))
def charge (w : ℕ) (x z : X) :=
  if z ∈ Set.range (box g (4*w) x) then 8/(w:ℝ)^2 else 0

theorem shallow (hw : 4*w ≤ n) (u : Torus I n) (i : I)
    (h : ¬((∀ j, (u j).val < 4*w) ∧ (∀ j, ((u+axis n i) j).val < 4*w))) :
    depth w u = 0 ∧ depth w (u+axis n i) = 0 := by
  have h₁ := NeZero.pos w
  have : Fact (1 < n) := ⟨by omega⟩
  by_cases he : ∃ j, j ≠ i ∧ 4*w ≤ (u j).val
  · obtain ⟨j,hj,hz⟩ := he
    have hh : (u+axis n i) j = u j := by simp [axis,hj]
    exact ⟨depth_face (i := j) (.inr (by omega)),depth_face (i := j) (.inr (by rw [hh]; omega))⟩
  push Not at he
  have hi : ¬ ((u i).val < 4*w ∧ ((u+axis n i) i).val < 4*w) := by
    intro hh
    apply h
    constructor <;> intro j <;> by_cases hj : j = i
    · exact hj.symm ▸ hh.1
    · exact he j hj
    · exact hj.symm ▸ hh.2
    simpa [axis,hj] using he j hj
  have hu := (u i).val_lt
  have hv : ((u+axis n i) i).val = ((u i).val+1)%n := by
    simp [axis,ZMod.val_add,ZMod.val_one]
  rcases lt_or_eq_of_le (show (u i).val+1 ≤ n by omega) with ht|ht
  · rw [Nat.mod_eq_of_lt ht] at hv
    exact ⟨depth_face (i := i) (by omega),depth_face (i := i) (by omega)⟩
  rw [ht,Nat.mod_self] at hv
  exact ⟨depth_face (i := i) (by omega),depth_face (i := i) (.inl hv)⟩

theorem smooth (hw : 4*w ≤ n) (x : X) :
    SmoothPatch δ (axis (4*w)) (box g (4*w) x) (sink g w x) (residue g w x)
      (charge g w x) := by
  have hp := NeZero.pos w
  refine ⟨box_inj g hw x,fun z => Real.sin_sq_add_cos_sq _,?_,?_,?_⟩
  · intro z hz
    rw [box_mem_iff g hw] at hz
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    have he : depth w (coord g x z) = 0 := depth_face (i := i) (.inr (by omega))
    simp [sink,residue,angle,he]
  · intro y i
    by_cases hh : (y i).val+1 < 4*w
    · exact .inl (box_step g (by omega) x y i hh)
    obtain ⟨hv,hk⟩ := box_wrap (by omega) y i hh
    have ha : depth w (castBox n y) = 0 :=
      depth_face (i := i) (.inr (by rw [castBox_val hw,hv]))
    have hb : depth w (castBox n (y+axis (4*w) i)) = 0 :=
      depth_face (i := i) (.inl (by rw [castBox_val hw,hk]))
    right
    simp only [sink,coord_box,angle,ha,hb,Nat.cast_zero,mul_zero,Real.sin_zero,and_self]
  intro z i
  by_cases hh : z ∈ Set.range (box g (4*w) x) ∧ z+δ i ∈ Set.range (box g (4*w) x)
  · simp only [charge,hh.1,hh.2,ite_true,bend,sink,residue,coord_step,and_self]
    exact energy_step hw _ _
  rw [box_mem_iff g hw,box_mem_iff g hw,coord_step] at hh
  obtain ⟨ha,hb⟩ := shallow hw _ _ hh
  simp only [bend,sink,residue,angle,coord_step,ha,hb,Nat.cast_zero,mul_zero,sub_self,
    zero_pow (by decide : 2 ≠ 0),add_zero,charge]
  constructor <;> split <;> positivity

end AH.Cell
