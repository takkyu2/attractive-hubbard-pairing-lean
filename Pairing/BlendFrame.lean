module

public import Pairing.SizeWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Applying the uniform scale to a pair of sampled histories -/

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
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}

variable {P Q : X → X → Word B I → Prop}
variable {k l : ℕ} {η : ℝ}

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "q₇" => (1/w₇)

variable {C J' : Type} [Fintype C] [Fintype J']
    (z' : J' → X) (v' : J' → Word C I) {d' : C → ℕ} {u' : C → ℝ}
    {P' : X → X → Word C I → Prop} {b' c'' e f : X} {W : Finset X}

variable {N : ℕ} {ε : ℝ}
local notation "t₈" => Timetable I L Γ₇ d u a₇ R₇ σ H D q₇ η
local notation "σ₀" => σ^d₁
local notation "q₉" => permission I m σ

structure IntervalCheck (L : ℕ) (d : B → ℕ) (u : B → ℝ) (σ H η : ℝ) : Prop where
  sides : σ ≤ L
  room : 2*(H*σ) ≤ L
  order : Function.Injective d
  nn : ∀ b, 0 ≤ u b
  fine : ∀ b, u b ≤ η
  lo : 2*σ^2 ≤ ∑ b, u b
  hi : ∑ b, u b ≤ 4*σ^2

structure Samples (d : B → ℕ) (u : B → ℝ) (m N : ℕ) (σ Z : ℝ) (b c' : X) : Prop where
  cap : Fintype.card J ≤ N
  ready : ∀ j, preparedBoth (regime I m σ) d u ((runway I m σ)^2)
    ((m:ℝ)^2*runway I m σ) (v j)
  out : cheap g (fun j => z₀ j - b) v (regime I m σ) d u ((runway I m σ)^2)
    (Z+1) (permission I m σ)
  back : cheap g (fun j => c' - z₀ j - dest δ (v j)) v (regime I m σ) (opposite d) u
    ((runway I m σ)^2) (Z+1) (permission I m σ)

variable (h : Fits I m N k σ D H ε η)
include h

omit [NeZero L] in
theorem Fits.schedule (s : IntervalCheck L d u σ H η) : t₈ :=
  h.2.2 L B d u s.sides s.room s.order s.nn s.fine s.lo s.hi

omit [NeZero L] in
theorem Fits.enough (t : Samples g z₀ v d u m N σ Z b c') :
    Crowd g z₀ v Γ₇ d u a₇ R₇ σ q₇ η q₉ Z b c' :=
  ⟨t.ready,t.out,t.back,h.1 _ t.cap⟩

omit h [NeZero L] in
theorem Fits.paid (t : Fits I m N k σ D H ε η)
    (s : IntervalCheck L d u σ H η) (hn : Fintype.card J ≤ k) :
    max (penaltyPair I Γ₇ a₇ R₇ q₇ (σ/2) Θ η (Fintype.card J)) 0 ≤ ε/σ₀ :=
  t.2.1 _ hn _ s.hi

end AH.Census.Group.Heat.Motion
