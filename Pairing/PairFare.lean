module

public import Pairing.PairDues
public import Pairing.TripCheck
public import Pairing.TripToll
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Background interaction and electron activity for a timed trip -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

variable {t : Trip X B C I} {v : Route X I A A'} {K₁ : Route X I A A' → ℝ}
local notation "Π₁" => timed a a' A A' δ x
local notation "F₁" => pay δ u u' P P' x y p s
local notation "F₀" => valid δ P P' x y p s

variable {z : B → X → ℝ} {z' : C → X → ℝ} {ν : ℝ}
    {keep : Route X I A A' → Prop}
local notation "Θ" => ((∑ b, u b) + (∑ b, u' b))
local notation "R₀" => Route X I A A'
def first (A : B → Bin n) (b : B) := (A b).first

def background (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (u : B → ℝ) (u' : C → ℝ)
    (z : B → X → ℝ) (z' : C → X → ℝ) (x : X) (t : Trip X B C I) :=
  Field.bill δ u z (front δ (first A) x t) + Field.bill δ u' z' (rear δ (first A') t)

def rebate (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (u : B → ℝ) (u' : C → ℝ)
    (z : B → X → ℝ) (z' : C → X → ℝ) (x : X) (keep : Route X I A A' → Prop)
    (v : Route X I A A') :=
  if keep v then Real.exp (-background A A' δ u u' z z' x v.1) else 0

def fare (a : Dial n X J) (a' : Dial n X J') (A : B → Bin n) (A' : C → Bin n)
    (δ : I → X) (u : B → ℝ) (u' : C → ℝ) (z : B → X → ℝ) (z' : C → X → ℝ)
    (P : X → X → Word B I → Prop) (P' : X → X → Word C I → Prop)
    (x y : X) (p : Bool → X) (s : Option Bool) (keep : Route X I A A' → Prop)
    (ν : ℝ) (v : Route X I A A') :=
  Real.exp (ν*((∑ b, u b) + (∑ b, u' b))) * debit (pay δ u u' P P' x y p s)
    (timed a a' A A' δ x) (rebate A A' δ u u' z z' x keep) v

structure Physical (u : B → ℝ) (u' : C → ℝ) (z : B → X → ℝ) (z' : C → X → ℝ) : Prop where
  left : ∀ b, 0 ≤ u b
  right : ∀ b, 0 ≤ u' b
  early : ∀ b x, 0 ≤ z b x
  late : ∀ b x, 0 ≤ z' b x

local notation "K₀" => rebate A A' δ u u' z z' x keep
local notation "D₀" => debit F₁ Π₁ K₀
local notation "Y₀" => fare a a' A A' δ u u' z z' P P' x y p s keep ν
local notation "B₀" => background A A' δ u u' z z' x

section
omit [Fintype X]

theorem Physical.bounded (h : Physical u u' z z') (v : R₀) : K₀ v ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 ≤ B₀ v.1 := add_nonneg (Field.bill_nn h.left h.early δ _)
    (Field.bill_nn h.right h.late δ _)
  rw [rebate]
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem Physical.nn (h : Physical u u' z z') (v : R₀) : 0 ≤ Y₀ v :=
  mul_nonneg (Real.exp_pos _).le ((priced h.left h.right h.bounded).nonneg _)

theorem ticket (hv : Y₀ v ≠ 0) : D₀ v ≠ 0 ∧ keep v ∧ F₀ v.1 := by
  have hb := (mul_ne_zero_iff.mp hv).2
  have hc := booked hb
  refine ⟨hb,?_,hc.1⟩
  by_contra hh
  exact hc.2.2.2 (ite_eq_right hh)

end

theorem fare_sum :
    (∑ v, Y₀ v) = Real.exp (ν*Θ) * ∑ v, D₀ v := by rw [mul_sum]; rfl

end Passage
end AH.Census.Group.Heat.Motion
