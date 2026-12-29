module

public import Pairing.ShearGauge
public import Pairing.ChartCut
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Derivatives of the inner load and of the exterior inverse -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

open Patch
variable {M D P E : SqR σ} {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}

def path (M D : SqR σ) (s : ℝ) := M + s • D

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem path_zero (M D : SqR σ) : path M D 0 = M := by simp [path]

omit [Fintype σ] [DecidableEq σ] in
theorem path_speed (M D : SqR σ) : Velocity (path M D) D := by
  intro i j
  simp only [path,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (D i j)).const_add (M i j)

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem path_part (M D : SqR σ) (r c : ι → σ) :
    Velocity (fun s => (path M D s).submatrix r c) (D.submatrix r c) :=
  fun _i _j => path_speed M D _ _

theorem log_speed {A : ℝ → SqR σ} {B : SqR σ} (ha : Velocity A B)
    (hm : (A 0).det ≠ 0) :
    HasDerivAt (fun s => Real.log (A s).det) (observe (A 0) B) 0 := by
  simpa only [observe,mul_div_cancel_left₀ _ hm] using! (ha.jacobi hm).log hm

def rateInv (A B : SqR ι) := -(A⁻¹ * B * A⁻¹)

def rateLoad (A : SqR ι) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (a : SqR ι) (b : Matrix ι κ ℝ) (c : Matrix κ ι ℝ) :=
  (c * A⁻¹ + C * rateInv A a) * B + C * A⁻¹ * b

abbrev applied (M : SqR σ) (r c : ι → σ) (v w : κ → σ) :=
  load (M.submatrix r c) (M.submatrix r w) (M.submatrix v c)

abbrev variation (M D : SqR σ) (r c : ι → σ) (v w : κ → σ) :=
  rateLoad (M.submatrix r c) (M.submatrix r w) (M.submatrix v c)
    (D.submatrix r c) (D.submatrix r w) (D.submatrix v c)

omit [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
theorem applied_speed (D : SqR σ) (h : (M.submatrix r c).det ≠ 0) (v w : κ → σ) :
    Velocity (fun s => applied (path M D s) r c v w) (variation M D r c v w) := by
  have hh := (path_part M D r c).inverse (by simpa using h)
  have hv : Velocity (fun s => (path M D s).submatrix v c) (D.submatrix v c) :=
    fun _i _j => path_speed M D _ _
  have hw : Velocity (fun s => (path M D s).submatrix r w) (D.submatrix r w) :=
    fun _i _j => path_speed M D _ _
  simpa only [variation,applied,rateLoad,rateInv,load,path_zero] using! (hv.mul hh).mul hw

omit [Fintype κ] [DecidableEq κ] in
theorem outside_speed (D : SqR σ) (h : M.det ≠ 0) (w v : κ → σ) :
    Velocity (fun s => (path M D s)⁻¹.submatrix w v) ((rateInv M D).submatrix w v) := by
  have hh := (path_speed M D).inverse (by simpa using h)
  rw [path_zero] at hh
  exact fun i j => hh _ _

def change (M P : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (v w : κ → σ) :=
  applied M r c v w - applied P r' c' v w

def changeRate (M D P E : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (v w : κ → σ) :=
  variation M D r c v w - variation P E r' c' v w

def outsidePart (M P : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (v w : κ → σ) :=
  1 + change M P r c r' c' v w * M⁻¹.submatrix w v

def outsideRate (M D P E : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (v w : κ → σ) :=
  changeRate M D P E r c r' c' v w * M⁻¹.submatrix w v +
    change M P r c r' c' v w * (rateInv M D).submatrix w v

theorem part_speed (D E : SqR σ) (hm : M.det ≠ 0)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (P.submatrix r' c').det ≠ 0)
    (v w : κ → σ) :
    Velocity (fun s => outsidePart (path M D s) (path P E s) r c r' c' v w)
      (outsideRate M D P E r c r' c' v w) := by
  have hc := (applied_speed D ha v w).sub (applied_speed E ha' v w)
  simpa only [outsidePart,outsideRate,change,changeRate,path_zero,zero_add] using!
    (Velocity.const 1).add (hc.mul (outside_speed D hm w v))

end AH.Wick.Flux
