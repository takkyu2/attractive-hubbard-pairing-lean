module

public import Pairing.LegPair
import Mathlib.Tactic.Positivity

/-! # Loss from additional prescribed partners, without any collective condition -/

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
local notation "W₀" => (fun b => walked δ b)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}

variable {P Q : X → X → Word B I → Prop}
local notation "price₀" => (8/σ)^d₁
variable {k l : ℕ} {η : ℝ}

variable {C J' : Type} [Fintype C] [Fintype J']
    (z' : J' → X) (v' : J' → Word C I) {d' : C → ℕ} {u' : C → ℝ}
    {P' : X → X → Word C I → Prop} {b' c'' e f : X} {W : Finset X}
local notation "f₆" => arrival z₀ v δ
local notation "h₆" => penaltyPair I A a R q (σ/2) Θ η (Fintype.card J)
local notation "h₇" => penaltyPair I A a R q (σ/2) (∑ b, u' b) η (Fintype.card J')
local notation "F₆" => leg δ u P
local notation "F₇" => leg δ u' P'
local notation "E₆" => leg δ u (trimLeg P (respect z₀ v δ d))
local notation "E₇" => leg δ u' (trimLeg P' (respect z' v' δ d'))
local notation "W₀" => (cube g l z \ taboo g k W)

variable [Nonempty I] [Fintype X]
    (s : Timetable I L A d u a R σ H D q η)
    (s' : Timetable I L A d' u' a R σ H D q η)
include s s'

variable (hv : ∀ j, preparedBoth A d u a R (v j))
    (hv' : ∀ j, preparedBoth A d' u' a R (v' j))
    (hr : 4*(Fintype.card I:ℝ)*R+1 ≤ k) (hi : away g z₀ k x) (hj : away g (arrival z' v' δ) k y)
include hv hv' hr hi hj

theorem open_loss (he : away g f₆ k e) (hf : away g z' k f) :
    broken F₆ F₇ x y e f - broken E₆ E₇ x y e f ≤ (max h₆ 0 + max h₇ 0) * price₀ :=
  broken_cost (Timetable.kernel g s _).toSmooth (Timetable.kernel g s' _).toSmooth
    (Timetable.kernel g s _).toSmooth (Timetable.kernel g s' _).toSmooth
    (le_max_right ..) (le_max_right ..)
    ((Timetable.loss g z₀ v s hv hr hi he).trans (le_max_left ..))
    ((Timetable.loss g z' v' s' hv' hr hf hj).trans (le_max_left ..))

theorem closed_loss (he : ∀ j, f₆ j ∈ W) (hf : ∀ j, z' j ∈ W) :
    joined F₆ F₇ x y - joined E₆ E₇ x y ≤
      ((W.card * (2*k+1)^d₁ : ℕ):ℝ)*price₀^2 + (max h₆ 0 + max h₇ 0) := by
  refine (joined_cost (Timetable.kernel g s P) (Timetable.kernel g s' P')
    (Timetable.kernel g s _).toSmooth (Timetable.kernel g s' _).toSmooth
    (le_max_right h₆ 0) (le_max_right h₇ 0) (taboo g k W) ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (taboo_le g))
      (sq_nonneg _)) le_rfl)
  intro w hw
  exact ⟨(Timetable.loss g z₀ v s hv hr hi (away_of_outside g _ hw he)).trans (le_max_left ..),
    (Timetable.loss g z' v' s' hv' hr (away_of_outside g _ hw hf) hj).trans (le_max_left ..)⟩

end AH.Census.Group.Heat.Motion
