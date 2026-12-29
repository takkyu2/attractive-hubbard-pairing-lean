module

public import Pairing.MotionLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A two-sided tube condition on any chain of cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
variable {𝒮 : Finset (Finset B)} {a R : ℝ}
open Stopping

def early (𝒮 : Finset (Finset B)) (u : B → ℝ) (T : ℝ) :=
  𝒮.filter fun S => elapsed u S ≤ T

def late (𝒮 : Finset (Finset B)) (u : B → ℝ) (T : ℝ) :=
  early (𝒮.image (fun S => Sᶜ)) u T

def joins (𝒮 : Finset (Finset B)) (u : B → ℝ) (T : ℝ) :=
  ∃ S ∈ 𝒮, elapsed u S ≤ T ∧ elapsed u Sᶜ ≤ T

def tube (𝒮 : Finset (Finset B)) (p : I → ℝ) (v : I → ℤ) (u : B → ℝ) (R : ℝ) (w : Word B I) :=
  rise w = v ∧ ∀ S ∈ 𝒮, ∀ i, |dev p u S w i| < R

def outside (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ) (T R : ℝ) (w : Word B I) :=
  leaves (early 𝒮 u T) p u R w ∨ leaves (late 𝒮 u T) p u R w

omit [Fintype I] [Fintype B] in
theorem early_order (hc : Ordered 𝒮) (u : B → ℝ) (T : ℝ) : Ordered (early 𝒮 u T) :=
  fun _ hs _ ht => hc _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1

omit [Fintype I] in
theorem late_order (hc : Ordered 𝒮) (u : B → ℝ) (T : ℝ) : Ordered (late 𝒮 u T) := by
  apply early_order _ u T
  intro S hS T hT
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hS
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hT
  exact (hc _ ha _ hb).symm.imp compl_subset_compl.mpr compl_subset_compl.mpr

omit [Fintype I] [NeZero L] in
theorem tube_of_join (hL : 2*R ≤ L) (hv : ∀ i, 2*Θ*p i = (v i:ℝ))
    (hj : joins 𝒮 u T) {w : Word B I} (hy : dest δ w = project g v)
    (h : ¬outside 𝒮 p u T R w) : tube 𝒮 p v u R w := by
  have hf (S : Finset B) (hs : S ∈ 𝒮) (ht : elapsed u S ≤ T) (i) :
      |dev p u S w i| < R :=
    lt_of_not_ge fun hi => h (.inl ⟨S,mem_filter.mpr ⟨hs,ht⟩,i,hi⟩)
  have hb (S : Finset B) (hs : S ∈ 𝒮) (ht : elapsed u Sᶜ ≤ T) (i) :
      |dev p u Sᶜ w i| < R :=
    lt_of_not_ge fun hi => h (.inr ⟨Sᶜ,mem_filter.mpr ⟨mem_image_of_mem _ hs,ht⟩,i,hi⟩)
  obtain ⟨S,hs,h₁,h₂⟩ := hj
  have he := lift_at_join g hL hv hy (hf S hs h₁) (hb S hs h₂)
  refine ⟨he,?_⟩
  intro Z hz i
  by_cases ht : elapsed u Z ≤ T
  · exact hf Z hz ht i
  have h₃ : elapsed u Zᶜ ≤ T := by
    have e (U : Finset B) : elapsed u U + elapsed u Uᶜ = Θ := sum_add_sum_compl _ _
    linarith only [e S,e Z,h₁,h₂,ht]
  have h₄ := dev_split (u := u) p Z w i
  rw [he,hv,sub_self] at h₄
  rw [eq_neg_of_add_eq_zero_left h₄,abs_neg]
  exact hb Z hz h₃ i

end AH.Census.Group.Heat.Motion
