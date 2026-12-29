module

public import Pairing.FanCost
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Avoidance of coincident sites and all directed bonds at the same cut -/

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
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

local notation "b₃" => opposite d
variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}
local notation "f₁" => (fun j => z₀ j - x)
local notation "z₁" => (expand f₁ δ)
local notation "v₁" => (shadowWord v)
local notation "z₂" => (mirror z₁ v₁ δ (y-x))
local notation "r₁" => (4*d₀*R+1)

def trained (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R : ℝ) (w : Word B I) :=
  steady A d u w ∧ gentle d u a R w

def preparedBoth (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R : ℝ) (w : Word B I) :=
  trained A d u a R w ∧ trained A (opposite d) u a R w

def off (δ : I → X) (d : B → ℕ) (x : X) (w : Word B I) :=
  ∀ j, ∀ S ∈ cuts d, x+walked δ S w ≠ z₀ j+walked δ S (v j) ∧
    ¬nextTo δ (x+walked δ S w) (z₀ j+walked δ S (v j))

omit [Fintype I] [Fintype J] in
theorem evades_off (h : evades z₁ v₁ δ d w) : off z₀ v δ d x w := by
  intro j S hS
  have h₀ := h S hS
  rw [← not_or]
  intro he
  apply h₀
  apply expand_covers f₁ v (j := j)
  have es : z₀ j - x + walked δ S (v j) = z₀ j + walked δ S (v j) - x := by abel
  dsimp only
  rw [es]
  rcases he with he|he
  · exact Or.inl (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact he))
  right
  obtain ⟨⟨⟨p,i⟩,l⟩,he,hf⟩ := he
  refine ⟨((p-x,i),l),?_,?_⟩
  · rw [show walked δ S w = x+walked δ S w - x by abel,he]
    cases l <;> simp [src]; abel
  rw [hf]
  cases l <;> simp [dst]; abel

omit [Fintype J] in
theorem audience_out (hv : ∀ j, preparedBoth A d u a R (v j))
    (hx : ∀ j, r₁ < (mileage g (z₀ j-x):ℝ)) :
    Audience g z₁ v₁ A d u a R :=
  ⟨fun j => ⟨separated_step g (hx j.1) j.2,(hv j.1).1.2⟩,fun j => (hv j.1).1.1⟩

omit [Fintype J] in
theorem audience_in (hv : ∀ j, preparedBoth A d u a R (v j))
    (hy : ∀ j, r₁ < (mileage g (z₀ j+dest δ (v j)-y):ℝ)) :
    Audience g z₂ v₁ A b₃ u a R := by
  refine ⟨fun j => ⟨?_,(hv j.1).2.2⟩,fun j => (hv j.1).2.1⟩
  have he : z₂ j = -(z₀ j.1 + dest δ (v j.1)-y + direction δ j.2) := by
    dsimp only [mirror,expand,shadowWord]
    abel
  rw [he,miles_neg]
  exact separated_step g (hy j.1) j.2

end AH.Census.Group.Heat.Motion
