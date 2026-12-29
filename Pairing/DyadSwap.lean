module

public import Pairing.MotionWide
import Mathlib.Tactic.Ring

/-! # Splicing two independent increments without normalizing either kernel -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

def depends (S : Finset B) (F : Word B I → ℝ) :=
  ∀ w w', (∀ b ∈ S, w b = w' b) → F w = F w'

def patch (S : Finset B) (w w' : Word B I) (b : B) := if b ∈ S then w b else w' b

def splice (S : Finset B) : Word B I × Word B I ≃ Word B I × Word B I where
  toFun a := (patch S a.1 a.2,patch S a.2 a.1)
  invFun a := (patch S a.1 a.2,patch S a.2 a.1)
  left_inv := by
    rintro ⟨w,w'⟩; ext b <;> by_cases h : b ∈ S <;> simp [patch,h]
  right_inv := by
    rintro ⟨w,w'⟩; ext b <;> by_cases h : b ∈ S <;> simp [patch,h]

theorem splice_law (S : Finset B) (r : Dir I → ℝ) (u : B → ℝ) (w w' : Word B I) :
    law r u (patch S w w') * law r 0 (patch S w' w) =
      law r (quiet Sᶜ u) w * law r (quiet S u) w' := by
  simp only [law,← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  by_cases h : b ∈ S <;> simp [patch,quiet,h,mul_comm]

def mean (r : Dir I → ℝ) (u : B → ℝ) (F : Word B I → ℝ) :=
  ∑ w, law r u w * F w

theorem mean_split {F G : Word B I → ℝ} (hf : depends S F) (hg : depends Sᶜ G)
    (r : Dir I → ℝ) (u : B → ℝ) :
    mean r u (fun w => F w * G w) = mean r (quiet Sᶜ u) F * mean r (quiet S u) G := by
  have he : ∑ w : Word B I, law r 0 w = 1 :=
    Stopping.normalized (P := draw r 0) (fun b => by rw [draw,chance_sum]; simp)
  unfold mean
  conv_lhs => rw [← mul_one (∑ w, _),← he]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type',← Equiv.sum_comp (splice S)]
  apply sum_congr rfl
  rintro ⟨w',w⟩ _
  change law r u (patch S w w') * (F (patch S w w') * G (patch S w w')) *
    law r 0 (patch S w' w) = _
  rw [hf (patch S w w') w (fun b hb => ite_eq_left hb),hg (patch S w w') w' (fun b hb => ite_eq_right (mem_compl.mp hb))]
  rw [mul_right_comm,splice_law]
  dsimp only
  ring

end AH.Census.Group.Heat.Motion
