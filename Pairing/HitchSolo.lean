module

public import Pairing.HitchSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded displacement and motion tests imply the bridge shape constraint -/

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
local notation "t₀" => timed d u

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}

variable {P Q : X → X → Word B I → Prop}
variable {k l : ℕ} {η : ℝ}

omit [Fintype I] in
theorem shortTrip.solo (ht : shortTrip d Z w) (hw : preparedBoth A d u a R w)
    (hu : ∀ b, 0 ≤ u b) (hv : 0 < Θ)
    (hD : Z ≤ D*σ) (hH : 2*Z < H*σ) : solo A d u a R σ H D w := by
  have hh (i) : |(rise w i:ℝ)| ≤ Z := ht _ (complete_cut d) i
  refine ⟨hw,fun i => (hh i).trans hD,rfl,?_⟩
  intro S hS i
  have ht₀ : 0 ≤ elapsed u S := sum_nonneg fun b _ => hu b
  have h₀ := elapsed_le hu S
  have hm : |2*elapsed u S*speed (rise w) Θ i| ≤ Z := by
    apply le_trans _ (hh i)
    rw [← speed_mean hv,abs_mul,abs_mul (2*Θ),abs_of_nonneg (by positivity : 0 ≤ 2*elapsed u S),
      abs_of_nonneg (by positivity : 0 ≤ 2*Θ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by norm_num)) (abs_nonneg _)
  apply lt_of_le_of_lt (abs_sub _ _) _
  linarith only [ht _ hS i,hm,hH]

omit [Fintype I] [NeZero L] in
theorem shortTrip.box (ht : shortTrip d Z w) (hS : S ∈ cuts d) :
    inBox g Z (walked δ S w) :=
  ⟨lifted S w,lifted_projects g S w,ht _ hS⟩

omit [Fintype I] [NeZero L] in
theorem shortTrip.last (ht : shortTrip d Z w) : inBox g Z (dest δ w) :=
  ht.box g (complete_cut d)

theorem leak_mono {H₀ : ℝ} (hh : H₀ ≤ H) : leak I H ≤ leak I H₀ := by
  unfold leak
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub_left hh 6)) (by positivity)) (by positivity)

end AH.Census.Group.Heat.Motion
