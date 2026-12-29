module

public import Pairing.TurnFare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform two-sided exclusion and an estimate without a collective background test -/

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
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

local notation "b₃" => opposite d
local notation "m₁" => (mirror z₀ v δ y)
variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}
local notation "Q₀" => (8/σ)^d₁
local notation "F₀" => tail I a q R * Q₀
local notation "B₀" => penalty δ u p y
local notation "r₀" => bothEnds z₀ v δ d u a R

local notation "D₀" => divisor I A
local notation "C₀" => ceilingFee I A a Θ
local notation "T₀" => ticket g A d u a p
local notation "T₁" => ticket g A b₃ u a p
local notation "Y₀" => (∑ j, T₀ (z₀ j) (v j))
local notation "Y₁" => (∑ j, T₁ (m₁ j) (v j))
local notation "U₀" => (F₀ + E / D₀ * Q₀)

structure Audience (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R : ℝ) : Prop where
  start : spacedStart g z₀ v d u a R
  walks : ∀ j, steady A d u (v j)

def exclusion (I : Type) [Fintype I] (A : Gauge) (a R q σ E : ℝ) :=
  2*(tail I a q R * (8/σ)^Fintype.card I + E / divisor I A * (8/σ)^Fintype.card I)

variable (s : Stem u p L a R q σ) (t : permitted u p L A) (hd : Function.Injective d)
    (hf : Audience g z₀ v A d u a R) (hb : Audience g (mirror z₀ v δ y) v A (opposite d) u a R)
include s t hd

omit [NeZero L] in
theorem few_tickets (f : Feasible u p A) : Y₀ ≤ Fintype.card J*C₀ :=
  (sum_le_sum fun j _ => ticket_cap g (z := z₀ j) (w := v j) s t hd f).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

include hf hb
variable [Nonempty I]

theorem avoid_price (he : Y₀ ≤ E) (he' : Y₁ ≤ E) :
    B₀ r₀ (exclusion I A a R q σ E) := by
  have hs := s.size
  have hp := ends_cost z₀ v s.drift s.nonneg
    (ticket_half (y := y) g z₀ v s t hd hf.start hf.walks)
    (ticket_half (y := y) g m₁ v s t (opposite_inj hd) hb.start hb.walks)
  have hm {x : ℝ} (hx : x ≤ E) : F₀ + x/D₀ * Q₀ ≤ U₀ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hx t.positive.le) (by positivity))
  unfold penalty at hp ⊢
  rw [exclusion,two_mul (F₀ + E/D₀ * Q₀)]
  exact hp.trans (add_le_add (hm he) (hm he'))

theorem few_price (f : Feasible u p A) :
    B₀ r₀ (exclusion I A a R q σ (Fintype.card J*C₀)) :=
  avoid_price g z₀ v s t hd hf hb (few_tickets g z₀ v s t hd f)
    (few_tickets g m₁ v s t (opposite_inj hd) f)

theorem few_free (f : Feasible u p A) (hp : p = 0) (S : Finset B) :
    restricted (fun _ => 1) u (fun w => ¬(evades z₀ v δ d w ∧ reserved S w) ∧ dest δ w = y) ≤
      exclusion I A a R q σ (Fintype.card J*C₀) + 2*d₀*elapsed u S := by
  have h := penalty.both (W := fun w => evades z₀ v δ d w ∧ reserved S w) s.drift s.nonneg
    (few_price g z₀ v s t hd hf hb f) (reserved_penalty s.drift s.nonneg S)
    (fun _ _ h₀ h₁ => ⟨h₀.2.2,h₁⟩)
  unfold penalty at h
  rwa [hp,zero_drift] at h

end AH.Census.Group.Heat.Motion
