module

public import Pairing.Jacobi
public import Pairing.TimeGreen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Exact finite changes and infinitesimal variations of the time matrix -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace
variable {n : ℕ} (K : SqR (Fin n)) (a b c : Fin n → ℝ)

def green := K * (pencil K a b)⁻¹

def tangent := -(green K a b * diagonal c * green K a b)

def current := ∑ i, c i * green K a b i i

theorem pencil_add :
    pencil K a (b+c) = pencil K a b + diagonal c * K := by
  ext i j
  simp only [pencil,Matrix.of_apply,Pi.add_apply,Matrix.add_apply,diagonal_mul]
  ring

theorem perturb (hz : (pencil K a b).det ≠ 0) :
    (pencil K a (b+c)).det = (pencil K a b).det * (1 + diagonal c * green K a b).det := by
  rw [pencil_add,Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr hz),
    Matrix.det_one_add_mul_comm]
  rfl

theorem resolvent (hz : (pencil K a b).det ≠ 0) (hz' : (pencil K a (b+c)).det ≠ 0) :
    green K a (b+c) - green K a b = -(green K a b * diagonal c * green K a (b+c)) := by
  have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz')
  conv_lhs at h => lhs; rw [pencil_add]
  have he := congrArg (green K a b * ·) h
  rw [Matrix.add_mul,Matrix.mul_add,mul_one,← mul_assoc,← mul_assoc,← mul_assoc] at he
  have hw : green K a b * pencil K a b = K := by
    rw [green,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz),mul_one]
  rw [hw,mul_assoc (green K a b * diagonal c)] at he
  change green K a (b+c) + green K a b * diagonal c * green K a (b+c) = _ at he
  calc
    _ = green K a (b+c) - (green K a (b+c) + green K a b * diagonal c * green K a (b+c)) :=
      congrArg (green K a (b+c) - ·) he.symm
    _ = _ := by abel

theorem tangent_entry (i j : Fin n) :
    tangent K a b c i j = -∑ k, green K a b i k * c k * green K a b k j := by
  unfold tangent
  rw [Matrix.neg_apply,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]

theorem current_eq : current K a b c = (diagonal c * green K a b).trace := by
  simp only [current,trace,diag_apply,Matrix.diagonal_mul]

variable {w : ℝ → Fin n → ℝ} {c : Fin n → ℝ}

theorem pencil_diff (hw : ∀ i, HasDerivAt (fun s => w s i) (c i) 0) :
    Velocity (fun s => pencil K a (w s)) (diagonal c * K) := by
  intro i j
  rw [Matrix.diagonal_mul]
  exact ((hw i).mul_const (K i j)).const_add _

theorem green_diff (hw : ∀ i, HasDerivAt (fun s => w s i) (c i) 0)
    (hz : (pencil K a (w 0)).det ≠ 0) :
    Velocity (fun s => green K a (w s)) (tangent K a (w 0) c) := by
  have h := (Velocity.const K).mul ((pencil_diff K a hw).inverse hz)
  simpa only [tangent,green,zero_mul,zero_add,mul_neg,Matrix.mul_assoc] using h

theorem det_diff (hw : ∀ i, HasDerivAt (fun s => w s i) (c i) 0)
    (hz : (pencil K a (w 0)).det ≠ 0) :
    HasDerivAt (fun s => (pencil K a (w s)).det)
      ((pencil K a (w 0)).det * current K a (w 0) c) 0 := by
  have h := (pencil_diff K a hw).jacobi hz
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc] at h
  rwa [current_eq]

variable {X : Type} [Fintype X] (x y : Fin n → X)

theorem closed_eq :
    closed x y a b = dimension X * (pencil (bareMatrix x y) a b).det := gate_det x y a b

theorem regular_iff : closed x y a b ≠ 0 ↔ (pencil (bareMatrix x y) a b).det ≠ 0 := by
  rw [closed_eq,mul_ne_zero_iff]
  exact and_iff_right (dim_pos (X := X)).ne'

theorem open_eq (hz : closed x y a b ≠ 0) :
    openLine x y a b = closed x y a b • green (bareMatrix x y) a b := by
  have hm := isUnit_iff_ne_zero.mpr ((regular_iff a b x y).mp hz)
  rw [green,← Matrix.smul_mul,← open_system,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hm,mul_one]

theorem closed_diff (hw : ∀ i, HasDerivAt (fun s => w s i) (c i) 0)
    (hz : closed x y a (w 0) ≠ 0) :
    HasDerivAt (fun s => closed x y a (w s))
      (closed x y a (w 0) * current (bareMatrix x y) a (w 0) c) 0 := by
  simp_rw [closed_eq,mul_assoc]
  exact (det_diff _ a hw ((regular_iff ..).mp hz)).const_mul _

end AH.Wick
