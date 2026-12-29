module

public import Pairing.MotionLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cost of any disjoint family of labelled cylinders -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Stopping
open Records

variable {B V : Type} {S T : Finset B} {w w' : B → V}
  {P Q : B → V → ℝ}

abbrev Stem (B V : Type) := Finset B × (B → V)

def agrees (p : Stem B V) (w : B → V) := ∀ b ∈ p.1, w b = p.2 b

def prefixMass (P : B → V → ℝ) (p : Stem B V) := ∏ b ∈ p.1, P b (p.2 b)

def Front (D : Finset (Stem B V)) :=
  ∀ p ∈ D, ∀ p' ∈ D, ∀ w, agrees p w → agrees p' w → p = p'

def present (D : Finset (Stem B V)) (w : B → V) := ∃ p ∈ D, agrees p w

variable {D : Finset (Stem B V)} {p : Stem B V}

theorem prefix_nn (h : ∀ b v, 0 ≤ P b v) (p : Stem B V) : 0 ≤ prefixMass P p :=
  prod_nonneg fun _ _ => h _ _

theorem Front.at_most (hd : Front D) (w : B → V) (f : Stem B V → ℝ) :
    ∑ p ∈ D, (if agrees p w then f p else 0) =
      if h : present D w then f h.choose else 0 := by
  by_cases h : present D w
  · have he := h.choose_spec
    rw [dite_eq_left h,sum_eq_single_of_mem h.choose he.1,ite_eq_left he.2]
    exact fun p hp hn => ite_eq_right (fun e => hn (hd _ hp _ he.1 w e he.2))
  rw [dite_eq_right h]
  exact sum_eq_zero fun p hp => ite_eq_right fun e => h ⟨p,hp,e⟩

variable [Fintype B] [Fintype V]

def bill (P : B → V → ℝ) (w : B → V) := ∏ b, P b (w b)

omit [Fintype V] in
theorem bill_nn (h : ∀ b v, 0 ≤ P b v) (w : B → V) : 0 ≤ bill P w :=
  prod_nonneg fun _ _ => h _ _

theorem normalized (h : ∀ b, ∑ v, P b v = 1) : ∑ w, bill P w = 1 := by
  unfold bill
  rw [← Fintype.prod_sum (κ := fun _ : B => V) P]
  simp [h]

theorem evaluate (P : B → V → ℝ) (p : Stem B V) :
    ∑ w, (if agrees p w then bill P w else 0) =
      prefixMass P p * ∏ b ∈ p.1ᶜ, ∑ v, P b v := by
  let f (b : B) (v : V) := if b ∈ p.1 → v = p.2 b then P b v else 0
  have he (w : B → V) : (∏ b, f b (w b)) = if agrees p w then bill P w else 0 := by
    simp only [f,prod_ite_zero,mem_univ,true_implies,agrees,bill]
    congr 1
  have ha (b : B) (hb : b ∈ p.1) : ∑ v, f b v = P b (p.2 b) := by simp [f,hb]
  have hc (b : B) (hb : b ∈ p.1ᶜ) : ∑ v, f b v = ∑ v, P b v := by
    simp [f,mem_compl.mp hb]
  rw [← sum_congr rfl (fun w _ => he w),← Fintype.prod_sum (κ := fun _ : B => V) f,
    ← prod_mul_prod_compl p.1,prod_congr rfl ha,prod_congr rfl hc,prefixMass]

theorem Front.all (hd : Front D) (P : B → V → ℝ) :
    ∑ p ∈ D, prefixMass P p * ∏ b ∈ p.1ᶜ, ∑ v, P b v =
      ∑ w, if present D w then bill P w else 0 := by
  simp_rw [← evaluate]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by
    rw [hd.at_most w (fun _ => bill P w)]
    split <;> rfl

end AH.Census.Stopping
