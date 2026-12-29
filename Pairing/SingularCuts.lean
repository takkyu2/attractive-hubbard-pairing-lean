module

public import Pairing.NonsingularCuts
public import Pairing.PolynomialGate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The same cut identity at a zero of the partition determinant -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X : Type} [Fintype X] {n k : ℕ}
  {v w : Fin k → Fin (n+1)} {x y : Fin k → X}
  {F : Fin (n+1) → Single X}
  (a b : Fin (n+1) → X) (c d : Fin (n+1) → ℝ)


open Algebraic

theorem Algebraic.Entries.force_rows {ι κ : Type} [Fintype ι] [Fintype κ]
    {M : ℝ → SqR ι} (h : Entries M) (u v : κ → ι) :
    Entries (fun t => force (M t) u v) := by
  have h₁ : Entries (fun t => gather v - gather u * M t) :=
    fun i j => (const _).sub (((fixed (gather u)).mul h) i j)
  exact fun i j => (h i j).add (((fixed (gather u)ᵀ).mul h₁) i j)

theorem force_fields (hv : StrictMono v) (hw : StrictMono w)
    (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ j, F (w j) = f (y j))
    (he : ∀ i ∈ slots v ∪ slots w, c i = 1 ∧ d i = 0) :
    (force (system a b c d) (cutAt w y) (cutAt v x)).det^2 =
      amplitude (gates a b c d) F (slots v ∪ slots w) ^ 2 := by
  let C (t : ℝ) (i : Fin (n+1)) := c i + t*(1 - c i)
  let D (t : ℝ) (i : Fin (n+1)) := (1-t)*d i
  let M (t : ℝ) := system a b (C t) (D t)
  let P (t : ℝ) := gates a b (C t) (D t)
  have hc (i) : Algebraic (fun t => C t i) := (const _).add (arg.mul (const _))
  have hD (i) : Algebraic (fun t => D t i) := ((const _).sub arg).mul (const _)
  have hm : Entries M := by
    rintro ⟨i,z⟩ j
    simp only [M,row]
    by_cases e : b i = z
    · simp only [e,↓reduceIte]
      exact ((hc i).mul (const _)).add ((hD i).mul (const _))
    simp only [e,↓reduceIte]
    exact const _
  have hp (i : Fin (n+1)) : Entries (fun t => P t i) := by
    intro u z
    simp only [P,gates,gate,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((hc i).mul (const _)).add ((hD i).mul (const _))
  have ht : Algebraic (fun t => amplitude (P t) F (slots v ∪ slots w) ^ 2) := by
    apply Algebraic.sq
    apply Entries.trace
    apply Algebraic.sequence
    exact fun i => (hp i).mul (fixed _)
  have hn : (M 1).det ≠ 0 := by
    have h1 : M 1 = free n X := by
      ext ⟨i,z⟩ j
      simp [M,C,D,row]
    rw [h1,normalization]
    unfold dimension
    positivity
  have hh := hm.det.extend ((hm.force_rows (cutAt w y) (cutAt v x)).det.sq) ht hn
    (fun t h => regular_cuts a b (C t) (D t) hv hw hd hf hg
      (fun i hi => by simp [C,D,(he i hi).1,(he i hi).2]) h)
  simpa only [M,P,show C 0 = c by funext; simp [C],show D 0 = d by funext; simp [D]]
    using hh

end AH.Wick.Clock
