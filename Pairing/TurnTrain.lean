module

public import Pairing.TurnIdle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Simultaneous two-way movement tests with arbitrary reserved bins -/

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
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

local notation "b₃" => opposite d
local notation "p₁" => drift p
variable {D E F G : ℝ}

structure Gauge where
  n : ℕ
  hops : ℝ
  h : ℕ → ℝ
  m : ℕ
  K : ℝ

structure Feasible (u : B → ℝ) (p : I → ℝ) (A : Gauge) : Prop where
  long : ∑ b, u b < (A.n:ℝ)
  hops : 0 ≤ A.hops
  scale : ∀ j, 1 ≤ A.h j
  rise : ∀ j, 2*A.h j ≤ A.h (j+1)
  pos : 0 ≤ A.K
  drift : ∀ j < 2*A.m, ∀ i, 8*A.h j*|p i| ≤ 1

def steady (A : Gauge) (d : B → ℕ) (u : B → ℝ) (w : Word B I) :=
  paced d u A.hops w ∧ rhythm d u A.h A.m (8*A.K+1) w

def testedWalk (A : Gauge) (d : B → ℕ) (u : B → ℝ) (S : Finset B) (w : Word B I) :=
  steady A d u w ∧ steady A (opposite d) u w ∧ reserved S w

def training (I : Type) [Fintype I] (A : Gauge) :=
  A.n * Real.exp (-(A.hops-8*(Fintype.card I:ℝ))) + rhythmCost I A.n A.m A.K

variable {A : Gauge}

theorem steady_tail (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : ∀ b, u b ≤ 1) (hd : Function.Injective d) (t : Feasible u p A) :
    restricted p₁ u (fun w => ¬steady A d u w) ≤ training I A := by
  apply le_trans _ (add_le_add (pace_bound hp hu hd hc t.long t.hops)
    (rhythm_bound hp hu hc hd t.scale t.rise t.pos t.drift t.long))
  apply union_pair (drift_nn hp) hu
  intro w hw
  exact or_iff_not_imp_left.mpr (fun h₀ h₁ => hw ⟨not_not.mp h₀,h₁⟩)

theorem tests_cost (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : ∀ b, u b ≤ 1) (hd : Function.Injective d) (t : Feasible u p A) (S : Finset B) :
    penalty δ u p y (testedWalk A d u S) (training I A + (training I A + 2*d₀*elapsed u S)) :=
  penalty.both hp hu (penalty.raw hp hu (steady_tail hp hu hc hd t))
    (penalty.both (W := fun w => steady A b₃ u w ∧ reserved S w) hp hu
      (penalty.raw hp hu (steady_tail hp hu hc (opposite_inj hd) t))
      (reserved_penalty hp hu S) (fun _ _ => And.intro)) (fun _ _ => And.intro)

omit [Fintype I] in
theorem paced_total {J₀ : ℝ} (hu : ∀ b, 0 ≤ u b) (ht : Θ < n) (hw : paced d u J₀ w) :
    (jumps univ w:ℝ) ≤ n*J₀ := by
  rw [← paid_moves,← block_sum (d := d) hu ht]
  apply le_trans _ (show ∑ _ ∈ range n, J₀ = n*J₀ by rw [sum_const,card_range,nsmul_eq_mul]).le
  exact sum_le_sum fun j _ => (paid_moves _ _).le.trans (hw j)

end AH.Census.Group.Heat.Motion
