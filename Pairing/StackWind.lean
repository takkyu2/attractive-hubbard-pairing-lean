module

public import Pairing.StackOrth
public import Pairing.StackSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An extensive winding bound from single-plane safety alone -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

open Plate QXY QXY.Dipole
variable {n : ℕ} {T : Rates η D} {p' : Bool → K × Site n}
  {P₀ : Book (lift K (@Prod.fst (Site n) Bool)) (lift K tip) p' J}
  {f : Ω → K × Bond n → ℤ}

def transverse (d : Bool) (k : K) (t : K × Bond n → ℤ) :=
  Park.crossings n (plane k t) d

structure Supplied (T : Rates η D)
    (P₀ : Book (lift K (@Prod.fst (Site n) Bool)) (lift K tip) p' J)
    (μ : Mean Ω) (idx : Ω → J) (f : Ω → K × Bond n → ℤ) (Z : ℝ) : Prop where
  law : P₀.Observed μ idx f Z
  pos : 0 < Z
  small : ∀ j, P₀.fee j ≠ 0 → ∀ k, T.small (plane k (P₀.N j))
  safe : ∀ k, Park.Safe μ (fun o => T.dial (plane k (P₀.N (idx o)))) (fun o => plane k (f o))

namespace Supplied

variable (h : Supplied T P₀ μ idx f Z)
include h

theorem each (k : K) :
    Sound T (focus P₀ (Park.pins 0) k) μ idx (fun o => plane k (f o)) Z := by
  refine ⟨marginal h.law _ k,h.pos,fun j hf => h.small j (fun he => hf ?_) k,h.safe k⟩
  simp [focus,he]

theorem wind (d : Bool) (b : J → ℝ) :
    (Fintype.card K:ℝ) * (reward 8 / 32) ≤
      μ (fun o => (b (idx o) + ∑ k, transverse d k (f o))^2) := by
  let g := fun t => Park.crossings n t d
  let X := fun k o => noise P₀ (idx o) k g (plane k (f o))
  let V := fun j => b j + ∑ k, average P₀ j k g
  have hl (k) : reward 8 / 32 ≤ μ (fun o => (X k o)^2) := by
    have hh := (h.each k).wind d (fun j => -average P₀ j k g)
    simpa only [X,noise,sub_eq_neg_add,g] using hh
  refine le_trans (accumulate (X := X) (V := fun o => V (idx o))
    (fun _ _ hne => orth h.law h.pos hne g g) (fun k => mean_cancel h.law h.pos k g V) hl) ?_
  exact (μ.congr fun o => by
    simp only [X,V,noise,sum_sub_distrib,g,transverse]
    ring).le

end Supplied
end AH.Stack
