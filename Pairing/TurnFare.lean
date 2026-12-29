module

public import Pairing.TurnTrain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A common contact tariff and its per-background cap in dimensions two and three -/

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
local notation "Θ" => ∑ b, u b
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}
local notation "Q₀" => (8/σ)^d₁
local notation "F₀" => tail I a q R * Q₀
local notation "B₀" => penalty δ u p y
local notation "b₀" => checkedHalf z₀ v δ d u a R

def ticket (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a : ℝ) (p : I → ℝ) (z : X) (w : Word B I) :=
  if Fintype.card I = 2 then wake g d u a p z w else listed g d u a A.hops p z w

def divisor (I : Type) [Fintype I] (A : Gauge) :=
  if Fintype.card I = 2 then A.m * nearMass I (8*A.K+1+1+1)
  else Real.exp (-(2*(Fintype.card I:ℝ))*1)

def ceilingFee (I : Type) [Fintype I] (A : Gauge) (a T : ℝ) :=
  if Fintype.card I = 2 then logCost I a T else rootCost I a A.hops

def permitted (u : B → ℝ) (p : I → ℝ) (L : ℕ) (A : Gauge) :=
  Fintype.card I = 3 ∨ ∃ M, Rings u p L A.h A.m (8*A.K+1) M

omit [NeZero L] in
theorem permitted.positive (ht : permitted u p L A) : 0 < divisor I A := by
  unfold divisor
  split
  next h =>
    rcases ht with ht | ⟨M,hM⟩
    · omega
    exact mul_pos (Nat.cast_pos.mpr hM.count) (near_pos I _)
  exact Real.exp_pos _

omit [NeZero L] in
theorem ticket_nn (hu : ∀ b, 0 ≤ u b) : 0 ≤ ticket g A d u a p z w := by
  unfold ticket; split; exact wake_nn g hu; exact listed_nn g

variable (s : Stem u p L a R q σ) (t : permitted u p L A) (hd : Function.Injective d)
include s t hd

omit [NeZero L] in
theorem ticket_cap (f : Feasible u p A) :
    ticket g A d u a p z w ≤ ceilingFee I A a Θ := by
  have ha : 1 ≤ a := by linarith only [s.initial]
  rcases t with h₃|⟨M,hM⟩
  · have h : d₁ ≠ 2 := by omega
    rw [ticket,ceilingFee,ite_eq_right h,ite_eq_right h]
    exact listed_cap g h₃ hd s.nonneg f.long ha f.hops
  rw [ticket,ceilingFee,ite_eq_left hM.two,ite_eq_left hM.two]
  exact wake_cap g hM.two hd s.nonneg s.step ha

theorem ticket_half [Nonempty I] (hz : spacedStart g z₀ v d u a R)
    (hv : ∀ j, steady A d u (v j)) :
    B₀ b₀ (F₀ + (∑ j, ticket g A d u a p (z₀ j) (v j)) / divisor I A * Q₀) := by
  rcases t with h₃|⟨M,hM⟩
  · have h : d₁ ≠ 2 := by omega
    simp only [ticket,divisor,ite_eq_right h]
    exact listed_half g z₀ v s hz (fun j => (hv j).1)
  simp only [ticket,divisor,ite_eq_left hM.two]
  exact planar_half g z₀ v s hM hd hz (fun j => (hv j).2)

end AH.Census.Group.Heat.Motion
