module

public import Pairing.PatchMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear cutoff angles on a discrete box with zero values at both faces -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral Split
variable {I : Type} [Fintype I] [Nonempty I] {n w : ℕ} [NeZero n] [NeZero w]

def margin (w : ℕ) (z : ZMod n) := min w (min z.val (4*w-1-z.val))
def depth (w : ℕ) (u : Torus I n) := univ.inf' univ_nonempty (fun i => margin w (u i))
def angle (w : ℕ) (u : Torus I n) := Real.pi/(2*w) * depth w u

omit [NeZero w] [NeZero n] in
theorem depth_le (u : Torus I n) (i : I) : depth w u ≤ margin w (u i) :=
  inf'_le (fun j => margin w (u j)) (mem_univ i)

omit [NeZero w] in
theorem margin_step (hw : 4*w ≤ n) (z : ZMod n) :
    margin w z ≤ margin w (z+1) + 1 ∧ margin w (z+1) ≤ margin w z + 1 := by
  by_cases h : w = 0
  · simp [margin,h]
  have hh := z.val_lt
  have : Fact (1 < n) := ⟨by omega⟩
  simp only [margin,ZMod.val_add,ZMod.val_one]
  rcases lt_or_eq_of_le (show z.val + 1 ≤ n by omega) with hv|hv
  · rw [Nat.mod_eq_of_lt hv]; omega
  rw [hv,Nat.mod_self]; omega

omit [NeZero w] in
theorem depth_step (hw : 4*w ≤ n) (u : Torus I n) (i : I) :
    depth w u ≤ depth w (u + axis n i) + 1 ∧
    depth w (u + axis n i) ≤ depth w u + 1 := by
  have h (j : I) :
      margin w (u j) ≤ margin w ((u + axis n i) j) + 1 ∧
      margin w ((u + axis n i) j) ≤ margin w (u j) + 1 := by
    by_cases hj : j = i
    · simpa only [Pi.add_apply,axis,ite_eq_left hj] using margin_step hw (u j)
    simp [axis,hj]
  constructor
  · suffices depth w u - 1 ≤ depth w (u + axis n i) by omega
    exact le_inf' _ _ fun j _ => Nat.sub_le_iff_le_add.mpr
      ((depth_le _ j).trans (h j).1)
  suffices depth w (u + axis n i) - 1 ≤ depth w u by omega
  exact le_inf' _ _ fun j _ => Nat.sub_le_iff_le_add.mpr
    ((depth_le _ j).trans (h j).2)

theorem angle_step (hw : 4*w ≤ n) (u : Torus I n) (i : I) :
    |angle w u - angle w (u+axis n i)| ≤ 2/(w:ℝ) := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  have hh := depth_step hw u i
  have he : |(depth w u:ℝ) - depth w (u+axis n i)| ≤ 1 := by
    have a : (depth w u:ℝ) ≤ depth w (u+axis n i)+1 := by exact_mod_cast hh.1
    have b : (depth w (u+axis n i):ℝ) ≤ depth w u+1 := by exact_mod_cast hh.2
    rw [abs_le]; constructor <;> linarith
  rw [angle,angle,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ Real.pi/(2*w) by positivity)]
  apply (mul_le_of_le_one_right (by positivity) he).trans
  field_simp
  linarith only [Real.pi_le_four]

theorem energy_step (hw : 4*w ≤ n) (u : Torus I n) (i : I) :
    (Real.sin (angle w u)-Real.sin (angle w (u+axis n i)))^2 +
      (Real.cos (angle w u)-Real.cos (angle w (u+axis n i)))^2 ≤ 8/(w:ℝ)^2 := by
  have ha := angle_step hw u i
  have hs := pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_sin_sub_sin_le ..).trans ha) 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_cos_sub_cos_le ..).trans ha) 2
  rw [sq_abs] at hs hc
  exact (add_le_add hs hc).trans_eq (by ring)

omit [NeZero w] [NeZero n] in
theorem depth_face {u : Torus I n} {i : I} (h : (u i).val = 0 ∨ 4*w-1 ≤ (u i).val) :
    depth w u = 0 := by
  have hh : depth w u ≤ margin w (u i) := depth_le u i
  unfold margin at hh
  omega

end AH.Cell
