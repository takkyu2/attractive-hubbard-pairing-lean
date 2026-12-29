module

public import Pairing.StencilCount
public import Pairing.RelativeGas
public import Pairing.AnyTick
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A tested exterior with actual electronic records on a fixed time mesh -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}

structure Scene (C X I : Type) [Fintype X] [Fintype I] (n : ℕ) where
  L : Frame C
  ends : Socket L.I L.Y (Node X I (side n))
  record : (L.I → Pick L.Y) → L.Paths → Finset L.I → Record X (side n)
  tests : L.Tests
  start : L.Perm
  initial : L.Paths

namespace Scene
variable (s : Scene C X I n)
local notation "𝕃" => Scene.L s

def matrix (δ : I → X) (t U μ β : ℝ) (i₀ : I)
    (l : (𝕃).I → Pick (𝕃).Y) (f : (𝕃).Paths) (S : Finset (𝕃).I) :=
  spacetime δ t U μ β i₀ (s.record l f S)

def full (r : (𝕃).Perm) (w : (𝕃).I → Option Bool) (f : (𝕃).Paths) :=
  s.record (line r w) f univ

def anchor := s.full s.start (shut _) s.initial

def possible (r : (𝕃).Perm) (w : (𝕃).I → Option Bool) (f : (𝕃).Paths) :=
  Background.inside (𝕃).g (𝕃).W (line r w) f univ

def accepted (r : (𝕃).Perm) (w : (𝕃).I → Option Bool) (f : (𝕃).Paths) :=
  s.tests.accepted (r,w,f) ∧ s.possible r w f

structure Verified (s : Scene C X I n) (δ : I → X) (t U μ β : ℝ) (i₀ : I) : Prop where
  distinct : s.ends.Distinct
  known : Socket.determined (s.matrix δ t U μ β i₀)
  clock : ∀ r w f, sameClock s.anchor (s.full r w f)
  recover : ∀ r w f r' w' f', singly w → singly w' → s.possible r w f → s.possible r' w' f' →
    s.full r w f = s.full r' w' f' → r = r' ∧ w = w' ∧ f = f'
  stable : ∀ r w f, singly w → s.possible r w f → ∀ S,
    (s.ends.links (line r w) S).valid (s.matrix δ t U μ β i₀ (line r w) f S)

def central (p : Bool → X) (τ : Stamp (side n) (width X I)) :=
  (∀ z, s.ends.loss z = (τ,p z)) ∧ ∀ z, s.ends.gain z = (τ,p (!z))

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem one_row {σ : Type} [Fintype σ] [DecidableEq σ] (A : SqR σ) (x y : σ) :
    (force A (fun _ : Fin 1 => y) (fun _ => x)).det = A.adjugate x y := by
  rw [Matrix.adjugate_apply]
  congr 1
  ext i j
  rw [Matrix.updateRow_apply]
  by_cases h : i = y
  · subst i
    rw [ite_eq_left rfl,Pi.single_apply]
    have he := force_at A (u := fun _ : Fin 1 => y)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => x) 0 j
    by_cases h : x = j
    · subst j; simpa using he
    simpa [h,Ne.symm h] using he
  rw [ite_eq_right h,force_out A _ (by rintro ⟨_,rfl⟩; exact h rfl)]

end Scene

end AH.Fibre.Lane
