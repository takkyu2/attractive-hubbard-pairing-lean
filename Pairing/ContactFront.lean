module

public import Pairing.MotionControl
public import Pairing.MotionKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Disjoint first-hit prefixes paid by a later one-time density -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (cost : A → ℝ)

def keep (S : Finset B) (u : B → ℝ) (b : B) := if b ∈ S then u b else 0

omit [Fintype B] in
theorem keep_nn (hu : ∀ b, 0 ≤ u b) (S : Finset B) (b : B) : 0 ≤ keep S u b := by
  unfold keep; split; exact hu _; exact le_rfl

omit [Fintype B] in
theorem keep_le (hu : ∀ b, 0 ≤ u b) (S : Finset B) (b : B) : keep S u b ≤ u b := by
  unfold keep; split; exact le_rfl; exact hu _

theorem keep_total (S : Finset B) (u : B → ℝ) : ∑ b, keep S u b = elapsed u S := by
  simp only [elapsed,keep,sum_ite_mem,univ_inter]

omit [Fintype B] in
theorem quiet_keep (S T : Finset B) (u : B → ℝ) :
    quiet S (keep T u) = keep (T \ S) u := by
  funext b
  by_cases h : b ∈ S <;> simp [quiet,keep,h]

omit [Fintype B] in
theorem keep_prefix {a : Log B I} (ha : a.1 ⊆ T) (r : Dir I → ℝ) (u : B → ℝ) :
    prefixMass (draw r (keep T u)) a = prefixMass (draw r u) a := by
  exact prod_congr rfl fun b hb => by rw [draw,keep,ite_eq_left (ha hb),draw]

def later (δ : I → X) (r : Dir I → ℝ) (u : B → ℝ) (a : Log B I) (T : Finset B) (x : X) :=
  if a.1 ⊆ T then massAt δ r (keep (T \ a.1) u) (x-walked δ a.1 a.2) else 0

theorem later_nn (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (a : Log B I) (T : Finset B) (x : X) :
    0 ≤ later δ r u a T x := by
  unfold later; split; exact massAt_nn hr (keep_nn hu _) _; exact le_rfl

theorem hit_partition (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hd : Front D)
    (T : Finset B) (x : X) :
    ∑ a ∈ D, prefixMass (draw r u) a * later δ r u a T x ≤
      massAt δ r (keep T u) x := by
  let E := D.filter fun a => a.1 ⊆ T
  have he : Front E := fun a ha b hb => hd a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have h := front_end (δ := δ) he r (keep T u) x
  apply le_trans _ (h.ge.trans (restricted_le (P' := fun w => dest δ w = x) hr
    (keep_nn hu T) (fun _ hw => hw.2)))
  apply le_of_eq
  simp only [later,mul_ite,mul_zero,← sum_filter]
  refine sum_congr rfl fun a ha => ?_
  rw [quiet_keep,keep_prefix (mem_filter.mp ha).2]

end AH.Census.Group.Heat.Motion
