module

public import Pairing.GateService
public import Pairing.SpanBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Count the source-to-destination entries of two physical intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock Records

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {N : ℕ} {δ : I → X} (t U μ β : ℝ) (T : Record X N)
  (s d : Span (Depth N (width X I)) X)

def crossTable (δ : I → X) := (lines δ t U μ β T).submatrix s.pos d.pos

def shared (a : Arc X I) :=
  (univ.image s.time).filter fun u => service I T u = some (.inl a) ∧ u ∈ univ.image d.time

omit [AddCommGroup X] in
theorem shared_iff (a : Arc X I) (u : Stamp N (width X I)) :
    u ∈ shared T s d a ↔ s.lo < u ∧ u ≤ s.hi ∧ d.lo < u ∧ u ≤ d.hi ∧
      service I T u = some (.inl a) := by
  simp only [shared,mem_filter,mem_image,mem_univ,true_and,s.pos_iff,d.pos_iff]
  tauto

variable {s d} {a : Arc X I} (hs : Simple δ)
    (hx : s.site = src δ a) (hy : d.site = dst δ a)
include hs hx hy

theorem cross_entry (i : s.Idx) (j : d.Idx) :
    crossTable t U μ β T s d δ i j =
      if service I T (s.time i) = some (.inl a) ∧ s.time i = d.time j then dt N*β*t else 0 := by
  rw [crossTable,Matrix.submatrix_apply,Span.pos,Span.pos,hx,hy,one_entry t U μ β hs]

theorem cross_sum :
    overlap (crossTable t U μ β T s d δ) = dt N*β*t*(shared T s d a).card := by
  have h₀ (i : s.Idx) : ∑ j, crossTable t U μ β T s d δ i j =
      if service I T (s.time i) = some (.inl a) ∧ s.time i ∈ univ.image d.time
        then dt N*β*t else 0 := by
    simp_rw [cross_entry t U μ β T hs hx hy]
    rw [← sum_image d.inj.injOn (f := fun v =>
      if service I T (s.time i) = some (.inl a) ∧ s.time i = v then dt N*β*t else 0)]
    by_cases he : service I T (s.time i) = some (.inl a) <;> simp [he]
  rw [overlap]
  simp_rw [h₀]
  rw [← sum_image s.inj.injOn (f := fun v =>
    if service I T v = some (.inl a) ∧ v ∈ univ.image d.time then dt N*β*t else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem cross_nn (ht : 0 < t) (hβ : 0 < β) (i : s.Idx) (j : d.Idx) :
    0 ≤ crossTable t U μ β T s d δ i j := by
  rw [cross_entry t U μ β T hs hx hy]
  unfold dt
  split <;> positivity

end AH.Sweep
