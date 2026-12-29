module

public import Pairing.Row
import Mathlib.Tactic.Ring

/-! # A gate list for each pin record and the one-colour derivative on it -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) (u : ℝ)

def jump (x y : X) : Row X := ⟨x,y,0,1,0⟩

omit [AddCommGroup X] in
theorem jump_action (x y : X) (r : ℝ) :
    (jump x y).action r = transfer x y := by simp [Row.action,jump,gate]

def stop (p : X × Bool) : Row X :=
  if p.2 then jump p.1 p.1 else ⟨p.1,p.1,1,-1,0⟩

omit [AddCommGroup X] in
theorem stop_action (p : X × Bool) (r : ℝ) : (stop p).action r = pin p := by
  unfold stop pin
  split <;> simp [Row.action,jump,gate,transfer,ft_f,sub_eq_add_neg]

def waitAt (x : X) : Row X := ⟨x,x,1,0,0⟩

omit [AddCommGroup X] in
theorem wait_action (x : X) (r : ℝ) : (waitAt x).action r = 1 := by simp [Row.action,waitAt,gate]

def drive (l : Index X I) : Row X :=
  ⟨head δ l,tail δ l,1,u*rate t μ β l,u*speed t i l⟩

omit [Fintype I] in
theorem drive_zero (l : Index X I) :
    (drive δ t μ β i u l).action 0 = (shear δ t μ β i u l).val := by
  simp [Row.action,drive,shear,gate,T]

omit [Fintype I] in
theorem drive_deriv (l : Index X I) :
    HasDerivAt (fun r => (drive δ t μ β i u l).action r) (shear δ t μ β i u l).dot 0 := by
  have he := ((((hasDerivAt_id' (0:ℝ)).mul_const (u*speed t i l)).const_add
    (u*rate t μ β l)).smul_const (T δ l)).const_add (1 : Single X)
  simpa only [one_mul,Row.action,drive,gate,one_smul,T] using! he

def start (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] : Fin (width X I) :=
  ⟨0,Fintype.card_pos⟩

def program : Option (X × Bool) → Fin (width X I) → Row X
  | none => fun j => drive δ t (μ+U/2) β i u (order X I j)
  | some p => fun j => if j = start X I then stop p else waitAt p.1

theorem run_pin (p : X × Bool) (r : ℝ) :
    run (program δ t U μ β i u (some p)) r = pin p := by
  simp only [run,program,apply_ite (fun D => Row.action (X := X) r D),stop_action,wait_action,
    ordered_single]

def letters (u : ℝ) := switched (freeStep δ t (μ+U/2) β i) pin u

theorem run_init (p : Option (X × Bool)) :
    run (program δ t U μ β i u p) 0 = (letters δ t U μ β i u p).val := by
  cases p
  · simp only [run,program,drive_zero,letters,switched,freeStep,chain_val,ordered]
  exact run_pin ..

theorem run_deriv (p : Option (X × Bool)) :
    HasDerivAt (fun r => run (program δ t U μ β i u p) r) (letters δ t U μ β i u p).dot 0 := by
  cases p
  · exact chain_velocity (L := shear δ t (μ+U/2) β i u)
      (P := fun r l => (drive δ t (μ+U/2) β i u l).action r)
      (drive_deriv δ t _ β i u) (drive_zero δ t _ β i u) (order X I)
  simp only [run_pin,letters,switched]
  exact hasDerivAt_const ..

variable {n : ℕ} (R : Record X n)

def rows := flatten (fun k => program δ t U μ β i (dt n) (R k))

def word := chain (letters δ t U μ β i (dt n)) n R

theorem rows_init :
    run (rows δ t U μ β i R) 0 = (word δ t U μ β i R).val := by
  rw [rows,concatenate,word,chain_val]
  simp only [run_init,ordered]

theorem rows_deriv :
    HasDerivAt (fun r => run (rows δ t U μ β i R) r) (word δ t U μ β i R).dot 0 := by
  simp_rw [rows,concatenate]
  exact chain_velocity (P := fun r p => run (program δ t U μ β i (dt n) p) r)
    (run_deriv δ t U μ β i _) (run_init δ t U μ β i _) R

theorem weight_eq :
    value (rows δ t U μ β i R) = (word δ t U μ β i R).val.trace := by
  rw [← value_eq,rows_init]

theorem response_eq :
    derivative (rows δ t U μ β i R) = (word δ t U μ β i R).dot.trace :=
  (velocity _).unique ((traceLinearMap (Bits X) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 (rows_deriv δ t U μ β i R))

theorem signal_eq (x y : X) :
    value (prepend (jump x y) (rows δ t U μ β i R)) =
      ((word δ t U μ β i R).val * transfer x y).trace := by
  rw [← value_eq,prefixed,jump_action,rows_init,trace_mul_comm]

end AH.Sweep
