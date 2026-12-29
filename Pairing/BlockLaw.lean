module

public import QXY.Weights
import Mathlib.Tactic.Ring

/-! # Independence of disjoint tests under a countable product law -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tensor
open Function QXY.Ray


variable {I E Ω : Type} [Fintype E] {p : E → Ω → ℝ}
  {f g : (E → Ω) → ℝ} {S T : Finset E} {a b : ℝ}

structure Law (p : E → Ω → ℝ) : Prop where
  nn : ∀ i x, 0 ≤ p i x
  total : ∀ i, HasSum (p i) 1

def den (p : E → Ω → ℝ) (x : E → Ω) := ∏ i, p i (x i)

def Reads (S : Finset E) (f : (E → Ω) → ℝ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

structure Pays (p : E → Ω → ℝ) (f : (E → Ω) → ℝ) (a : ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  total : HasSum (fun x => den p x * f x) a

theorem Law.weight (h : Law p) (x : E → Ω) : 0 ≤ den p x :=
  prod_nonneg fun i _ => h.nn i _

theorem Law.mass (h : Law p) : HasSum (den p) 1 := by
  simpa only [prod_const_one] using! series_product (D := fun _ => Ω) h.total h.nn

theorem Law.unit (h : Law p) : Pays p (fun _ => 1) 1 := by
  refine ⟨fun _ => zero_le_one,?_⟩
  simpa only [mul_one] using h.mass

def splice (S : Finset E) (x y : E → Ω) (e : E) := if e ∈ S then x e else y e

def swap (S : Finset E) : ((E → Ω) × (E → Ω)) ≃ ((E → Ω) × (E → Ω)) where
  toFun w := (splice S w.2 w.1,splice S w.1 w.2)
  invFun w := (splice S w.2 w.1,splice S w.1 w.2)
  left_inv w := by ext i <;> by_cases h : i ∈ S <;> simp [splice,h]
  right_inv w := by ext i <;> by_cases h : i ∈ S <;> simp [splice,h]

theorem swap_den (p : E → Ω → ℝ) (S : Finset E) (x y : E → Ω) :
    den p (splice S y x) * den p (splice S x y) = den p x * den p y := by
  rw [den,den,den,den,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [splice,hi,mul_comm]

end AH.Tensor
