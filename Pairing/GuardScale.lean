module

public import Pairing.ClassicalClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Paying for bin ends from the same precision chosen for the clock rate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n L h : ℕ} {b : Bin n} {t U β η D : ℝ}

theorem Fine.boundary (hf : Fine D η (dilate t U)) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hη : 0 < η) (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (hd : D ≤ duration b.indices (β*scale t U)) :
    6*L * (dt (side n)*(β*scale t U)) ≤ η*duration b.indices (β*scale t U) ∧
    endCharge n L t β ≤ 2*η*duration b.indices (β*scale t U) := by
  let x := dt (side n)*(β*U/2)
  let y := dilate t U
  let z := dt (side n)*(β*scale t U)
  have hx : 0 < x := hg.pos
  have hz : 0 < z := by unfold z dt scale; positivity
  have hm : lowerTime D y ≤ x*b.len := by
    have he := (physical_scale n ht hU β).measure b.indices
    have hh := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (dilate t U)^200)
    rw [he,b.size] at hh
    unfold x lowerTime y
    linarith only [hh]
  have hh : x*(16*(L:ℝ)^2+h*b.len) ≤ η*b.len := hf.loss hg hη hm
  have he : x*(16*(L:ℝ)^2) ≤ η*b.len :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hx.le).trans hh
  have h₁ : 6*(L:ℝ) ≤ η*b.len := by
    have hu : 2 ≤ x*L := by unfold x; linarith only [hg.wide,hg.lo]
    linarith only [he,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) L),
      Nat.cast_nonneg (α := ℝ) L]
  have h₂ : (dt (side n)*β*t)^2 = z*x := by
    unfold z x scale
    field_simp
  rw [duration,b.size,show (b.len:ℝ)*dt (side n)*(β*scale t U) = b.len*z by unfold z; ring]
  constructor
  · exact (mul_le_mul_of_nonneg_right h₁ hz.le).trans_eq (by ring)
  rw [endCharge,mul_pow,h₂]
  linarith only [mul_le_mul_of_nonneg_right he hz.le,
    show 0 ≤ (L:ℝ)^2*x*z by positivity]

theorem abs_field (d : ℕ) {ν : ℝ} (hn : 0 ≤ ν) (hv : ν ≤ 1) :
    |ν-4*d| ≤ 1+4*d := by
  have hd := Nat.cast_nonneg (α := ℝ) d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem uniform_sum {α : Type} {S : Finset α} {M : ℕ} {f g : α → ℝ} {p : ℝ}
    (hw : S.card ≤ M) (hp : 0 ≤ p) (h : ∀ j ∈ S, |f j - g j| ≤ p) :
    |∑ j ∈ S, f j - ∑ j ∈ S, g j| ≤ M*p := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hp

end AH.Census.Group
