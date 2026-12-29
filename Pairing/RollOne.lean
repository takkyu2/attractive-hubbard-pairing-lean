module

public import Pairing.Model
import Mathlib.Tactic.Ring

/-! # Changing just one row in a finite table with independent entries -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

structure Dice (p : I → Ω → ℝ) : Prop where
  nn : ∀ i x, 0 ≤ p i x
  full : ∀ i, ∑ x, p i x = 1

def law (p : I → Ω → ℝ) (f : I → Ω) := ∏ i, p i (f i)
def mean (p : I → Ω → ℝ) (W : (I → Ω) → ℝ) := ∑ f, law p f * W f

def refresh (p : I → Ω → ℝ) (i : I) (W : (I → Ω) → ℝ) (f : I → Ω) :=
  ∑ x, p i x * W (update f i x)

omit [Fintype I] [Fintype Ω] in
def swap (i : I) : ((I → Ω) × Ω) ≃ ((I → Ω) × Ω) where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

variable (h : Dice p)
include h

theorem Dice.nonneg (f : I → Ω) : 0 ≤ law p f := prod_nonneg fun i _ => h.nn i _

theorem Dice.total : ∑ f, law p f = 1 := by
  rw [show law p = (fun f => ∏ i, p i (f i)) from rfl,← Fintype.prod_sum]
  simp only [h.full,prod_const_one]

theorem Dice.at_one (i : I) (V : Ω → ℝ) :
    mean p (fun f => V (f i)) = ∑ x, p i x * V x := by
  let g (j : I) (x : Ω) := p j x * (if j = i then V x else 1)
  have ha (f : I → Ω) : (∏ j, g j (f j)) = law p f * V (f i) := by
    simp only [law,g,prod_mul_distrib]
    simp
  have he := Fintype.prod_sum (κ := fun _ : I => Ω) g
  simp only [ha] at he
  rw [mean,← he,prod_eq_single i]
  · simp [g]
  · intro j _ he
    simp [g,he,h.full]
  simp

theorem Dice.refresh_eq (i : I) (W : (I → Ω) → ℝ) : mean p (refresh p i W) = mean p W := by
  let F (z : (I → Ω) × Ω) := law p z.1 * (p i z.2 * W z.1)
  have hF (f : I → Ω) (x : Ω) :
      F (swap i (f,x)) = law p f * (p i x * W (update f i x)) := by
    change law p (update f i x) * (p i (f i) * W (update f i x)) = _
    have he : law p (update f i x) = p i x * ∏ j ∈ univ.erase i, p j (f j) := by
      rw [law,← mul_prod_erase _ _ (mem_univ i),update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    rw [he,law,← mul_prod_erase _ _ (mem_univ i)]
    ring
  have hs := Equiv.sum_comp (swap i) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  simp only [hF] at hs
  simp only [F,← mul_sum,← sum_mul,h.full,one_mul] at hs
  exact hs

end AH.Roll
