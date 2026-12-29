module

public import Pairing.LegJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One set of mesh and price conditions for all short displacements -/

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

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}
local notation "Δ₀" => (Option (Dir I))
local notation "r₁" => (4*d₀*R+1)
local notation "n₀" => (Fintype.card Δ₀:ℝ)

variable {P Q : X → X → Word B I → Prop}
local notation "leg₀" => leg δ u
local notation "price₀" => (8/σ)^d₁
local notation "min₀" => tubeMass I D/σ^d₁
variable {k l : ℕ} {η : ℝ}

def admit (δ : I → X) (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R σ H D : ℝ)
    (x _ : X) (w : Word B I) :=
  journey z₀ v δ A d u a R σ H D (paused v d) x w

def respect (δ : I → X) (d : B → ℕ) (x _ : X) (w : Word B I) :=
  safe z₀ v δ d (paused v d) x w

def costTest (I : Type) [Fintype I] (A : Gauge) (a R σ q E η : ℝ) (j : ℕ) :=
  training I A + (training I A + 2*(Fintype.card I:ℝ)*((j*(A.n*A.hops)+2)*η)) +
  exclusion I A a R q (σ/2) ((Fintype.card (Option (Dir I)):ℝ)*E)

structure Timetable (I : Type) [Fintype I] (L : ℕ) (A : Gauge) (d : B → ℕ) (u : B → ℝ)
    (a R σ H D q η : ℝ) : Prop where
  order : Function.Injective d
  size : 0 ≤ D*σ
  step : 0 ≤ η
  bound : ∀ b, u b ≤ η
  routes : ∀ ξ : I → ℤ, (∀ i, |(ξ i:ℝ)| ≤ D*σ) → Route u A L ξ a R σ H D q

def away (k : ℕ) (x : X) := ∀ j, (k:ℝ) < (mileage g (z₀ j-x):ℝ)

def arrival (δ : I → X) (j : J) := z₀ j + dest δ (v j)

local notation "P₆" => admit z₀ v δ A d u a R σ H D
local notation "f₆" => arrival z₀ v δ
local notation "J₆" => Fintype.card J
local notation "h₆" => penaltyPair I A a R q (σ/2) Θ η J₆

structure Crowd (A : Gauge) (d : B → ℕ) (u : B → ℝ)
    (a R σ q η E Z : ℝ) (b c' : X) : Prop where
  ready : ∀ j, preparedBoth A d u a R (v j)
  out : cheap g (fun j => z₀ j - b) v A d u a (Z+1) E
  back : cheap g (fun j => c' - z₀ j - dest δ (v j)) v A (opposite d) u a (Z+1) E
  charge : costTest I A a R σ q E η (Fintype.card J) ≤ floorMass I/8/σ^(Fintype.card I)

variable (s : Timetable I L A d u a R σ H D q η)
include s

omit [NeZero L] in
theorem Timetable.zero : Route u A L (0:I → ℤ) a R σ H D q :=
  s.routes _ fun i => by simpa using s.size

omit [NeZero L] in
theorem Timetable.nonneg : ∀ b, 0 ≤ u b := s.zero.stem.nonneg

omit [NeZero L] in
theorem Timetable.pos : 0 < σ := zero_lt_one.trans_le s.zero.scale.size

include g in
theorem Timetable.kernel [Fintype X] (P : X → X → Word B I → Prop) :
    SubKernel (leg₀ P) price₀ :=
  ⟨⟨fun _ _ => leg_nn s.nonneg,by have := s.pos; positivity,
    fun _ _ => leg_upper s.zero.stem s.zero.scale g⟩,leg_left s.nonneg,leg_right s.nonneg⟩

variable [Nonempty I]

theorem Timetable.floor (h : Crowd g z₀ v A d u a R σ q η E Z b c')
    (hr : r₁ ≤ k) (hz : D*σ ≤ Z+1)
    (hx : inBox g Z (b-x)) (hy : inBox g Z (c'-y)) (hxy : inBox g (D*σ) (y-x))
    (hi : away g z₀ k x) (hj : away g f₆ k y) :
    min₀ ≤ leg₀ P₆ x y := by
  obtain ⟨ξ,hξ,hv⟩ := hxy
  refine journey_lower g z₀ v (s.routes ξ hv) s.order hξ.symm hz hx hy
    (fun j => hr.trans_lt (hi j)) (fun j => hr.trans_lt (hj j)) h.ready h.out h.back ?_
  have he := busy_time v s.order s.nonneg s.zero.feasible.long h.ready s.step s.bound
  exact (add_le_add (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (by positivity)))) le_rfl).trans h.charge

theorem Timetable.loss (hv : ∀ j, preparedBoth A d u a R (v j))
    (hr : r₁ ≤ k) (hi : away g z₀ k x) (hj : away g f₆ k y) :
    leg₀ P x y - leg₀ (trimLeg P (respect z₀ v δ d)) x y ≤ h₆ := by
  have he : speed (0 : I → ℤ) Θ = 0 := by ext; simp [speed]
  have hs := s.zero.stem
  have ht := s.zero.fee
  have hf := s.zero.feasible
  rw [he] at hs ht hf
  exact (leg_loss s.nonneg).trans (collision_upper g z₀ v hs ht s.order hf s.step s.bound
    (fun j => hr.trans_lt (hi j)) (fun j => hr.trans_lt (hj j)) hv)

end AH.Census.Group.Heat.Motion
