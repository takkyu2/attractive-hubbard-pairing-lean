module

public import Pairing.MotionBridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Quantifier order and mesh size for a diffusive bridge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem mesh_le (I : Type) [Fintype I] (hu : ∀ b, 0 ≤ u b) (hu' : ∀ b, u b ≤ t) :
    mesh I u ≤ (2*(Fintype.card I:ℝ))^2*t*Θ := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun b _ => by
    rw [mul_pow,sq (u b),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu' b) (hu b)) (sq_nonneg _)

theorem choose_mesh (I : Type) [Fintype I] (hs : 0 < σ) :
    ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B] (u : B → ℝ),
      (∀ b, 0 ≤ u b) → (∀ b, u b ≤ h) → (∑ b, u b) ≤ 4*σ^2 →
      (∀ b, 2*(Fintype.card I:ℝ)*u b ≤ 1) ∧
      mesh I u ≤ floorMass I/(4*σ^Fintype.card I) := by
  let R := 2*(Fintype.card I:ℝ)
  let a := floorMass I/(4*σ^Fintype.card I)
  have hr : 0 ≤ R := by unfold R; positivity
  have ha : 0 < a := div_pos (floor_pos I) (by positivity)
  let h := min (1/(1+R)) (a/(1+R^2*(4*σ^2)))
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h,hh,?_⟩
  intro B _ u hu hu' ht
  constructor
  · intro b
    have h₁ := (le_div_iff₀ (by positivity : 0 < 1+R)).mp
      ((hu' b).trans (min_le_left ..))
    change R*u b ≤ 1
    linarith only [h₁,hu b]
  have h₁ : h * (1+R^2*(4*σ^2)) ≤ a :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  apply (mesh_le I hu hu').trans
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ R^2*h by positivity)).trans
    (by change R^2*h*(4*σ^2) ≤ a; linarith only [h₁,hh])

theorem diffusive_bridges (I : Type) [Fintype I] (D : ℝ) :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ σ : ℝ, s ≤ σ →
    ∃ h : ℝ, 0 < h ∧
    ∀ (L : ℕ) [NeZero L] (X : Type) [AddCommGroup X] (δ : I → X) (g : Grid δ L)
      (B : Type) [Fintype B] (u : B → ℝ) (y : X),
      σ ≤ L → (∀ b, 0 ≤ u b) → (∀ b, u b ≤ h) →
      2*σ^2 ≤ ∑ b, u b → (∑ b, u b) ≤ 4*σ^2 →
      (Spectral.width (g.lay.symm y):ℝ) ≤ D*σ →
      c/σ^Fintype.card I ≤ kernel δ u (0 : I → ℝ) y ∧
      kernel δ u (0 : I → ℝ) y ≤ (8/σ)^Fintype.card I := by
  refine ⟨nearMass I D,max 1 (D/slowness I),near_pos I D,le_max_left ..,?_⟩
  intro σ hs
  have hs₁ : 1 ≤ σ := (le_max_left ..).trans hs
  have hs' := zero_lt_one.trans_le hs₁
  have hD : D ≤ slowness I * σ := by
    rw [mul_comm]
    exact (div_le_iff₀ (slow_pos I)).mp ((le_max_right ..).trans hs)
  obtain ⟨h,hh,hm⟩ := choose_mesh I hs'
  refine ⟨h,hh,?_⟩
  intro L _ X _ δ g B _ u y hL hu hu' ht ht' hy
  obtain ⟨hl,he⟩ := hm B u hu hu' ht'
  refine ⟨kernel_low g hu hl hs₁ hL ht ht' hD he _ hy,?_⟩
  have hf := envelope g (ξ := 0) (fun i => by simp) hu hl hs' hL
    (by linarith only [ht,sq_nonneg σ]) y
  simpa [cost] using hf

end AH.Census.Group.Heat.Motion
