module

public import Pairing.PropagationInverse
public import Pairing.Access
public import Pairing.Veil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A volume-polynomial price suffices after reaching the far cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {X ι κ σ τ : Type} {r : ι → X} {c : κ → X} {u : σ → X}
open Patch

variable [Fintype ι] [DecidableEq ι]

def tripleCost (x : ℝ) := x * (1+2*x)^2

theorem triple_rank (l p : ι → ℝ) (a : ℝ) (Q : SqR ι) :
    let X := veil l p a * Q
    ((1 + (2:ℝ) • X) * X * (1 + (2:ℝ) • X)).trace = tripleCost (a * tension l p Q) := by
  dsimp only
  let X := veil l p a * Q
  have he : (X*X) = (a * tension l p Q) • X := Matrix.ext (veil_square l p a Q)
  change ((1 + (2:ℝ) • X) * X * (1 + (2:ℝ) • X)).trace = _
  rw [Matrix.add_mul,one_mul,Matrix.smul_mul,he,Matrix.mul_add,mul_one,Matrix.mul_smul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,he]
  have ht : X.trace = a * tension l p Q := veil_trace ..
  simp only [trace_add,trace_smul,smul_eq_mul,ht,tripleCost]
  ring

variable {A B D Q : SqR ι} {g : Gauge X}

theorem Gauge.rank_bound (h : Controls (g.lift r r A) B)
    (hw : Resolves B (1 + (2:ℝ) • B))
    {l p : ι → ℝ} {a : ℝ}
    (hb : Controls B (veil l p a * Q))
    (he : ∀ z, g.Pays r (g.atCut z r r A D) (veil l p a * Q) z) :
    |observe (1+A) D| * g.save ≤ tripleCost (a * tension l p Q) := by
  have hh := Controls.one.add (hb.inflate (show 0 ≤ (2:ℝ) by norm_num))
  have hu := (hh.mul (Controls.reflect hb.pos)).mul hh
  exact (Gauge.estimate h hw he).trans (((le_abs_self _).trans hu.tr).trans_eq
    (triple_rank l p a Q))

variable [Fintype κ] {L : Matrix ι κ ℝ} {R : Matrix κ ι ℝ} {W : SqR κ}

def left (L : Matrix ι κ ℝ) (i : ι) := ∑ z, L i z
def right (R : Matrix κ ι ℝ) (i : ι) := ∑ z, R z i

omit [Fintype ι] [DecidableEq ι] in
theorem cap_coat (hl : Controls L L) (hr : Controls R R)
    (hw : Controls W W) (hm : ∀ i j, W i j ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Controls (coat L W R a) (veil (left L) (right R) b) := by
  apply (((hl.mul hw).mul hr).lift hab ha).mono
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,veil,Matrix.of_apply,mul_assoc,left,right,
    Matrix.mul_apply]
  refine mul_le_mul_of_nonneg_left ?_ (ha.trans hab)
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hr.pos k j)
  rw [Matrix.mul_apply]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (hl.pos i z) (hm z k)

end AH.Wick.Flux
