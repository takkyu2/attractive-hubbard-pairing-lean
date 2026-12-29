module

public import Pairing.GridMoment
import Mathlib.Tactic.Ring

/-! # An infinitesimal marked hop in the sparse spacetime matrix -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type} [Fintype X] (x y : Fin (n+1) → X) (a c : Fin (n+1) → ℝ)

def edit := (pick y)ᵀ * (diagonal c * pick x)

theorem edit_velocity {w : ℝ → Fin (n+1) → ℝ} (h : ∀ i, HasDerivAt (fun s => w s i) (c i) 0) :
    Velocity (fun s => system x y a (w s)) (edit x y c) := by
  have hd : Velocity (fun s => diagonal (w s)) (diagonal c) := by
    intro i j
    by_cases hij : i = j
    · simpa [hij] using h j
    simp only [Matrix.diagonal_apply,ite_eq_right hij]
    exact hasDerivAt_const ..
  have hu := (Velocity.const ((diagonal a - 1) * pick y * free n X)).add
    (hd.mul (Velocity.const (pick x)))
  have hv := (Velocity.const (free n X)).add ((Velocity.const (pick y)ᵀ).mul hu)
  simpa only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add] using! hv

theorem edit_trace (M : SqR (Grid n X)) :
    (M * edit x y c).trace = ∑ i, c i * M (i,x i) (i,y i) := by
  rw [edit,← Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (pick x),pick,pick,compression]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Matrix.submatrix_apply,atSite]

end AH.Wick.Clock
namespace AH.Sweep
open GibbsTrace Wick Records

variable {n m : ℕ} {X : Type} [Fintype X]

theorem padded_run (z : X) (R : Fin n → Fin m → Row X) (s : ℝ) :
    run (padded z R) s = run (flatten R) s := by
  rw [concatenate,run,regroup]
  simp only [padded_first,padded_tick,padded_row,wait_action,one_mul,mul_one,run]

def measured (R : Fin (n+1) → Row X) :=
  ∑ j, (R j).c * (sparse R).adjugate (j,(R j).x) (j,(R j).y)

theorem measured_eq (R : Fin (n+1) → Row X) :
    HasDerivAt (fun s => (run R s).trace) (measured R) 0 := by
  let w (s : ℝ) (j) := (R j).b + s * (R j).c
  have hw (j) : HasDerivAt (fun s => w s j) ((Row.c ∘ R) j) 0 := by
    simpa only [w,Function.comp_apply,one_mul] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (R j).c).const_add (R j).b)
  have hh := (Wick.Clock.edit_velocity (Row.x ∘ R) (Row.y ∘ R) (Row.a ∘ R)
    (Row.c ∘ R) hw).det
  have he (s : ℝ) : (run R s).trace =
      (Wick.Clock.system (Row.x ∘ R) (Row.y ∘ R) (Row.a ∘ R) (w s)).det :=
    Wick.Clock.trace_eq_det ..
  simp_rw [he]
  rw [Wick.Clock.edit_trace,show w 0 = Row.b ∘ R by funext j; simp [w]] at hh
  exact hh

theorem measured_padded (z : X) (R : Fin n → Fin m → Row X) :
    measured (padded z R) = derivative (flatten R) := by
  have h := measured_eq (padded z R)
  simp_rw [padded_run] at h
  exact h.unique (velocity _)

end AH.Sweep
