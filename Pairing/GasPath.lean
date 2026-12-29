module

public import Pairing.GasSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated diagonal costs for any finite sequence of positions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Sweep Wick.Clock Sweep.Panel Wire Function

namespace Field

variable {X I J C B ι : Type} [AddCommGroup X]
    {δ : I → X} {e : J ↪ X} {F : J → C} {c : C} {x y : X}
    {u v : Bits J} {ν τ : ℝ}

variable [Fintype B] [Fintype I] {r : B → ℝ} {z : B → X → ℝ} {p q : B → X}

def bill (δ : I → X) (r : B → ℝ) (z : B → X → ℝ) (p : B → X) :=
  ∑ b, charge δ (z b) (p b) (r b)

def dues (δ : I → X) (r : B → ℝ) (p q : B → X) :=
  ∑ b, touch δ (p b) (q b) (r b)

def duesOf (δ : I → X) (r : B → ℝ) (w : ι → B → X) (i j : ι) :=
  dues δ r (w i) (w j)

omit [Fintype I] in
theorem dues_flip (δ : I → X) (r : B → ℝ) (p q : B → X) :
    dues δ r p q = dues δ r q p := by
  apply sum_congr rfl
  intro b _
  rw [touch,touch,bond_flip]

omit [Fintype I] in
theorem dues_nn (hr : ∀ b, 0 ≤ r b) (δ : I → X) (p q : B → X) :
    0 ≤ dues δ r p q := by
  refine sum_nonneg fun b _ => ?_
  have := hr b
  unfold touch bond
  split <;> positivity

theorem bill_nn (hr : ∀ b, 0 ≤ r b) (hz : ∀ b x, 0 ≤ z b x) (δ : I → X) (p : B → X) :
    0 ≤ bill δ r z p := by
  refine sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (by norm_num) (hr b)) (sum_nonneg fun a _ => hz b _)

omit [Fintype I] in
theorem dues_zero (h : ∀ b, ¬nextTo δ (p b) (q b)) : dues δ r p q = 0 := by
  apply sum_eq_zero
  intro b _
  rw [touch,bond,ite_eq_right (h b),mul_zero]

theorem bill_zero (h : ∀ b a, z b (near δ (p b) a) = 0) : bill δ r z p = 0 := by
  simp [bill,charge,h]

variable [Fintype J] {n : ℕ} {D : B → Bin n}
    {w : ι → B → X} {i : ι} {S : Finset ι} {a a' : B → Bits J}

def samples (e : J ↪ X) (F : J → C) (c : C) (z : B → X → ℝ) (w : ι → B → X)
    (S : Finset ι) (a : B → Bits J) :=
  ∀ b, Reads e F c (a b) (load (z b) (fun j => w j b) S)

theorem total (hd : Simple δ) (hi : i ∉ S)
    (hx : ∀ b, Interior e δ F c (w i b)) (hr : ∀ b, r b = duration (D b).indices τ)
    (ha : samples e F c z w S a) (hb : samples e F c z w (insert i S) a') :
    binned e δ F c D a' ν τ - binned e δ F c D a ν τ =
      (ν-2*Fintype.card I)*(∑ b, r b) - bill δ r z (w i) - ∑ j ∈ S, duesOf δ r w i j := by
  unfold binned bill duesOf dues
  rw [← sum_sub_distrib,mul_sum,← sum_sub_distrib,
    sum_comm (f := fun j b => touch δ (w i b) (w j b) (r b)),← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [hr b]
  exact spread hd hi (hx b) (ha b) (hb b)

end Field
end AH.Census.Group
