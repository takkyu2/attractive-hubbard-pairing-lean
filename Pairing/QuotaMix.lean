module

public import Pairing.QuotaAtoms
public import Pairing.QuotaCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditioning a witness while preserving the sector totals for each exterior -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I] [Fintype Ω]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ}
  {A : J → Prop} {free : J → Finset (Link n)} {marks : Ω → Finset I}

def pins3 {n : ℕ} (a b : Cell n) (z : Bool) := if z then b else a

variable {P : Book Link.src Link.dst (pins3 a b) J} {t : Ω → Link n → ℤ}

def mix (P : Book Link.src Link.dst (pins3 a b) J) (A : J → Prop)
    (μ : Mean Ω) (idx : Ω → J) (free : J → Finset (Link n)) (marks : Ω → Finset I) :
    Swarm n (Link n) I Ω where
  weight o := prob μ o * P.rate A (idx o)
  nonneg _ := mul_nonneg (prob_nn ..) (P.rate_nn ..)
  N o := P.N (idx o)
  D o := P.D (idx o)
  free o := free (idx o)
  marks := marks

local notation "𝓜" => mix P A μ idx free marks

omit [Fintype J] [Fintype I] in
theorem integrate (s : Option Bool) (F : Ω → (Link n → ℤ) → ℝ) :
    ((𝓜).law Link.src Link.dst (fun o => P.due s (idx o))).sum (fun z => F z.1 z.2) =
      μ (fun o => P.rate A (idx o) * P.part s (idx o) (F o)) := by
  rw [Swarm.law_sum,← integral]
  refine sum_congr rfl fun o _ => ?_
  simp only [mix,Book.part,mul_assoc,mul_comm]

omit [Fintype J] [Fintype I] in
theorem norm (s : Option Bool) :
    ((𝓜).law Link.src Link.dst (fun o => P.due s (idx o))).total =
      μ (fun o => P.rate A (idx o) * P.size s (idx o)) :=
  integrate (P := P) (A := A) (μ := μ) (idx := idx) (free := free) (marks := marks) s (fun _ _ => 1)

omit [Fintype J] [Fintype I] in
theorem closed_eq :
    (𝓜).base Link.src Link.dst = (𝓜).law Link.src Link.dst (fun o => P.due none (idx o)) := by
  simp only [Book.due_base]; rfl

omit [Fintype J] [Fintype I] in
theorem minus_eq :
    (𝓜).minus Link.src Link.dst a b =
      (𝓜).law Link.src Link.dst (fun o => P.due (some false) (idx o)) := by
  simp only [Book.due,Tie.shift]; rfl

omit [Fintype J] [Fintype I] in
theorem plus_eq :
    (𝓜).plus Link.src Link.dst a b =
      (𝓜).law Link.src Link.dst (fun o => P.due (some true) (idx o)) := by
  have hh : Tie.change (pins3 a b) (some true) = - Route.delta a b := by
    rw [Tie.shift,Route.delta,neg_sub]; rfl
  simp only [Book.due,hh,sub_neg_eq_add]; rfl

end AH.Quotas
