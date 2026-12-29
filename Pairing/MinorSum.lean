module

public import Pairing.Probes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absolute minor moments with no invertibility hypothesis -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wick
open Wire Wire.Many

variable {n k : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]

def minorWeight {m : ℕ} (P F : Fin m → Single X) (v w : Fin k → Fin m) :=
  (amplitude P F ∅)^2 * |((amplitude P F ∅)⁻¹ • entries P F v w).det|

omit [AddCommGroup X] in
theorem minorWeight_eq {m : ℕ} (P F : Fin m → Single X) {v w : Fin k → Fin m}
    (hp : ∀ i, Pure (P i)) (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, Creates F (v i)) (hg : ∀ i, Destroys F (w i)) :
    minorWeight P F v w = |amplitude P F (slots v ∪ slots w) * amplitude P F ∅| := by
  unfold minorWeight
  by_cases hz : amplitude P F ∅ = 0
  · simp [hz]
  have he := congrArg (fun z : ℝ => |z|) (minor P F hp hv hw hd hf hg hz)
  have hsgn : |orientation k * switches v w| = 1 := by
    have hs : (orientation k * switches v w)^2 = 1 := by
      rw [mul_pow,orientation_sq,switch_sq,one_mul]
    rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  change |_ / _| = |_ * _| at he
  rw [abs_mul,hsgn,one_mul,abs_div] at he
  rw [← he,abs_mul,← sq_abs (amplitude P F ∅)]
  have hz' := abs_ne_zero.mpr hz
  field_simp

variable (S : Finset (Fin (side n))) (δ : I → X) (t U μ β u : ℝ) (T : Records.Tape n X)
  (F : Fin (side n) → Single X)

def gateWeight (j : Coord n) : ℝ :=
  if j ∈ times S then (if T j = none then 1 else 0)
  else Records.rates (β*U/2) (β*U/2 * Fintype.card X) u (T j)

def board (i : Fin (side n)) : Single X :=
  if i ∈ S then 1
  else (Records.letters (oneColor δ t (μ+U/2) β) 0 Records.pin u (T (zIndex n i))).val

theorem board_pure (i : Fin (side n)) : Pure (board S δ t U μ β u T i) := by
  unfold board
  split
  · exact pure_one
  cases T (zIndex n i)
  · exact pure_free ..
  exact pure_pin _

def inserted (S' : Finset (Fin (side n))) (j : Coord n) : Single X :=
  let i := (zIndex n).symm j
  board S δ t U μ β u T i * field F S' i

theorem inserted_trace (S' : Finset (Fin (side n))) :
    (cycleProd (inserted S δ t U μ β u T F S')).trace = amplitude (board S δ t U μ β u T) F S' := by
  simp only [cycleProd,inserted,amplitude,ordered,Function.comp_def,Equiv.symm_apply_apply]

theorem factorize (j : Coord n) :
    place (times S) (layer F) (Records.exactStep δ t U μ β u) j (T j) =
    gateWeight S U β u T j •
      (inserted S δ t U μ β u T F S j ⊗ₖ inserted S δ t U μ β u T F ∅ j) := by
  by_cases h : j ∈ times S
  · cases he : T j <;> simp [place,h,gateWeight,inserted,board,field,mem_times.mp h,layer,he]
  have hn := mt mem_times.mpr h
  simp only [place,gateWeight,inserted,board,field,ite_eq_right h,ite_eq_right hn,notMem_empty,
    ite_false,mul_one,Equiv.apply_symm_apply]
  cases T j <;> rfl

variable {F} (v w : Fin k → Fin (side n))

def moment (F : Fin (side n) → Single X) :=
  let S := slots v ∪ slots w
  ∑ T : Records.Tape n X, |∏ j, gateWeight S U β u T j| * minorWeight (board S δ t U μ β u T) F v w

theorem moment_eq (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, Creates F (v i)) (hg : ∀ i, Destroys F (w i)) :
    moment δ t U μ β u v w F =
      total (times (slots v ∪ slots w)) (layer F) (Records.exactStep δ t U μ β u) := by
  unfold moment total
  refine sum_congr rfl fun T _ => ?_
  simp_rw [factorize,Records.kron_trace,inserted_trace]
  rw [minorWeight_eq _ _ (board_pure (slots v ∪ slots w) δ t U μ β u T) hv hw hd hf hg,abs_mul (∏ j, _)]

end AH.Wick
