module

public import Pairing.CurrentAccess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Price of a cut derivative of a Schur complement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

open Patch
namespace Gauge
variable {X : Type} {r c : ι → X} {v w : κ → X} {g : Gauge X}
  {A D G K : SqR ι} {B b : Matrix ι κ ℝ} {C e : Matrix κ ι ℝ} {z : X}

def flat (ι : Type) (b : ℝ) : SqR ι := Matrix.of fun _ _ => b

variable {p a d : ℝ} {F : SqR ι}

omit [DecidableEq ι] in
theorem flat_pair (d a : ℝ) (F : SqR ι) :
    flat ι d * (a • F.map abs) * flat ι d = flat ι (d^2*a*volume F) := by
  ext i j
  rw [Matrix.mul_apply]
  conv_rhs => rw [flat,Matrix.of_apply,volume,sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [flat,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  ring

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem flat_cross (a d b₀ : ℝ) (C : Matrix κ ι ℝ) (B : Matrix ι κ ℝ) :
    (a • C.map abs) * flat ι d * (b₀ • B.map abs) =
      veil (leftSize C) (rightSize B) (a*d*b₀) := by
  ext i j
  rw [Matrix.mul_apply,veil,Matrix.of_apply,rightSize,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul,leftSize,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [flat,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  ring

def toll (a d p : ℝ) := a*d*2 + 1*(d^2*a*p)*2 + 1*d*a

theorem load_bound (ha : A.det ≠ 0)
    (hi : Controls (g.lift c r A⁻¹) (flat ι d))
    (hb : Controls (g.lift r w B) ((2:ℝ) • B.map abs))
    (hd : g.Pays c (g.atCut z r c A D) (a • F.map abs) z)
    (he : g.Pays c (g.atCut z v c C e) (a • C.map abs) z)
    (hf : g.Pays w (g.atCut z r w B b) (a • B.map abs) z) :
    g.Pays w (g.atCut z v w (load A B C) (rateLoad A B C D b e))
      (veil (leftSize C) (rightSize B) (toll a d (volume F))) z := by
  have h₀ : Controls C ((1:ℝ) • C.map abs) := by rw [one_smul]; exact fun _ _ => le_rfl
  have hh := cut_load ha hi h₀ hb hd he hf
  rw [Matrix.add_mul,flat_pair,flat_cross,flat_cross,flat_cross] at hh
  refine hh.mono (fun i j => le_of_eq ?_)
  simp only [Matrix.add_apply,veil,Matrix.of_apply,toll]
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem widen {l p L P : κ → ℝ} {A : SqR κ} {d d' : ℝ}
    (h : g.Pays w A (veil l p d) z)
    (hn : 0 ≤ d) (hl : ∀ i, 0 ≤ l i) (hp : ∀ i, 0 ≤ p i) (hd : d ≤ d')
    (hl' : ∀ i, l i ≤ L i) (hp' : ∀ i, p i ≤ P i) :
    g.Pays w A (veil L P d') z := by
  refine h.mono fun i j => ?_
  exact mul_le_mul (mul_le_mul hd (hl' i) (hl i) (hn.trans hd)) (hp' j) (hp j)
    (mul_nonneg (hn.trans hd) ((hl i).trans (hl' i)))

end Gauge
end AH.Wick.Flux
