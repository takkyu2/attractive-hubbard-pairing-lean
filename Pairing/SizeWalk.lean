module

public import Pairing.SizeRoom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial support of a line qualifying for reassignment -/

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

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}

variable {P Q : X → X → Word B I → Prop}
variable {k l : ℕ} {η : ℝ}

omit [Fintype I] [Fintype B] [NeZero L] in
theorem lifted_projects (S : Finset B) (w : Word B I) :
    project g (lifted S w) = walked δ S w := by
  apply g.lay.symm.injective
  rw [project,g.lay.symm_apply_apply]
  exact funext fun i => (walked_project g S w i).symm

omit [Fintype I] in
theorem solo.travel (h : solo A d u a R σ H D w) (hu : ∀ b, 0 ≤ u b)
    (ht : 0 < Θ) (hS : S ∈ cuts d) (i : I) : |(lifted S w i:ℝ)| ≤ (D+H)*σ := by
  let t := speed (rise w) Θ
  have h₁ : 0 ≤ elapsed u S := sum_nonneg fun _ _ => hu _
  have h₂ := elapsed_le hu S
  have he := h.2.2.2 S hS i
  have hh : |2 * elapsed u S * t i| ≤ D*σ := by
    apply le_trans _ (h.2.1 i)
    rw [← speed_mean ht,abs_mul,abs_mul (2*Θ),abs_of_nonneg (by positivity : 0 ≤ 2*elapsed u S),
      abs_of_nonneg (by positivity : 0 ≤ 2*Θ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (abs_nonneg _)
  have hg : |(lifted S w i:ℝ)| ≤ |dev t u S w i| + |2*elapsed u S*t i| := by
    simpa [dev] using abs_add_le (dev t u S w i) (2*elapsed u S*t i)
  exact hg.trans ((add_le_add he.le hh).trans_eq (by ring))

omit [Fintype I] [NeZero L] in
theorem solo.position (h : solo A d u a R σ H D w) (hu : ∀ b, 0 ≤ u b)
    (ht : 0 < Θ) (hS : S ∈ cuts d) : inBox g ((D+H)*σ) (walked δ S w) :=
  ⟨lifted S w,lifted_projects g S w,h.travel hu ht hS⟩

omit [Fintype I] [NeZero L] in
theorem solo.last (h : solo A d u a R σ H D w) : inBox g (D*σ) (dest δ w) :=
  ⟨rise w,lifted_projects g univ w,h.2.1⟩

variable {C : Type} [Fintype C] {u' : C → ℝ} {d' : C → ℕ}
    {w₂ : Word C I} {U₂ : Finset C}

omit [Fintype I] [NeZero L] in
theorem solo.follows (h : solo A d u a R σ H D w) (h' : solo A d' u' a R σ H D w₂)
    (hu : ∀ b, 0 ≤ u' b) (ht : 0 < ∑ b, u' b) (hS : U₂ ∈ cuts d') :
    inBox g ((2*D+H)*σ) (dest δ w + walked δ U₂ w₂) :=
  inBox.mono g (inBox.add g (solo.last g h) (solo.position g h' hu ht hS))
    (by apply le_of_eq; ring)

end AH.Census.Group.Heat.Motion
