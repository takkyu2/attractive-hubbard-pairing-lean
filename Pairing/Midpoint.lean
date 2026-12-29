module

public import Pairing.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Midpoint reflection for real gauges and even Schatten moments -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
namespace AH.TimeGauge
open Board

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

def moment (n : ℕ) (A : M) := ((A*Aᵀ)^n).trace

theorem reflect_trace (n : ℕ) (A : M) : moment n Aᵀ = moment n A := by
  rw [moment,moment,transpose_transpose,trace_switch_pow]

theorem power_pair {s : Finset M} {A B : M} (ha : A ∈ s) (hb : B ∈ s) (n : ℕ) :
    (A*B)^n ∈ words s (n+n) := by
  induction n with
  | zero => rw [pow_zero]; exact Board.zero
  | succ k ih =>
    rw [show k.succ+k.succ = (k+k)+(1+1) by omega,pow_succ]
    exact combine ih (combine (letter ha) (letter hb))

theorem maximum_word {s : Finset M} {n : ℕ} {x : M} (hn : 0 < n) (hx : x ∈ words s (n+n)) :
    ∃ y ∈ s, x.trace ≤ moment n y := by
  let S := s ∪ s.image Matrix.transpose
  have h : Stable S := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_right _ (mem_image_of_mem _ ha)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [transpose_transpose]; exact mem_union_left _ hb
  have he {k : ℕ} {w : M} (hw : w ∈ words s k) : w ∈ words S k := by
    induction k generalizing w with
    | zero => exact hw
    | succ k ih =>
      obtain ⟨a,ha,b,hb,rfl⟩ := Board.succ.mp hw
      exact Board.succ.mpr ⟨a,mem_union_left _ ha,b,ih hb,rfl⟩
  obtain ⟨a,ha,hh⟩ := Board.maximum h hn (he hx)
  change x.trace ≤ moment n a at hh
  rcases mem_union.mp ha with ha|ha
  · exact ⟨a,ha,hh⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [reflect_trace] at hh
  exact ⟨b,hb,hh⟩

theorem gauge_add (v w : ι → ℝ) (A : M) :
    gauge (v+w) A = gauge v (gauge w A) := by
  ext i j
  rw [gauge_apply,gauge_apply,gauge_apply,← mul_assoc,← Real.exp_add,Pi.add_apply,Pi.add_apply]
  congr 2
  ring

theorem gauge_pow (v : ι → ℝ) (A : M) (n : ℕ) :
    gauge v (A^n) = (gauge v A)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,(shift_one v).gauge_fixed]
  | succ k ih => rw [pow_succ,gauge_mul,ih,pow_succ]

theorem middle {n : ℕ} (hn : 0 < n) (A : M) (v w : ι → ℝ) :
    moment n (gauge v A) ≤
    max (moment n (gauge (w+v) A)) (moment n (gauge (-w+v) A)) := by
  let B := gauge v A
  let s : Finset M := {gauge w B,(gauge (-w) B)ᵀ}
  have h₁ : gauge w B ∈ s := by simp [s]
  have h₂ : (gauge (-w) B)ᵀ ∈ s := by simp [s]
  obtain ⟨x,hx,hh⟩ := maximum_word hn (power_pair h₁ h₂ n)
  rw [gauge_t,neg_neg,← gauge_mul,← gauge_pow,gauge_trace] at hh
  rw [gauge_add,gauge_add (-w)]
  apply hh.trans
  rcases mem_insert.mp hx with rfl|he
  · exact le_max_left ..
  rw [mem_singleton.mp he,reflect_trace]
  exact le_max_right ..

end AH.TimeGauge
