module

public import Pairing.StopFront
public import Pairing.MotionChange
import Mathlib.Tactic.Ring

/-! # Conditioning on a stopped prefix by an involution on full words -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}


open Stopping
abbrev Log (B I : Type) := Stem B (Option (Dir I))

def quiet (S : Finset B) (u : B → ℝ) (b : B) : ℝ := if b ∈ S then 0 else u b

def swap (p : Log B I) (w : Word B I) (b : B) :=
  if b ∈ p.1 then Equiv.swap none (p.2 b) (w b) else w b

omit [Fintype I] in
theorem swap_involution (p : Log B I) : Function.Involutive (swap p) := by
  intro w
  funext b
  by_cases h : b ∈ p.1 <;> simp [swap,h]

def replace (p : Log B I) := Equiv.ofBijective (swap p) (swap_involution p).bijective

omit [Fintype I] in
theorem agrees_swap (p : Log B I) (w : Word B I) :
    Stopping.agrees p (swap p w) ↔ ∀ b ∈ p.1, w b = none := by
  constructor
  · intro h b hb
    apply (Equiv.swap none (p.2 b)).injective
    simpa only [swap,ite_eq_left hb,Equiv.swap_apply_left] using h b hb
  intro h b hb
  simp [swap,h b hb,hb]

def draw (r : Dir I → ℝ) (u : B → ℝ) (b : B) := chance r (u b)

theorem zero_chance (r : Dir I → ℝ) (v : Option (Dir I)) :
    chance r 0 v = if v = none then 1 else 0 := by cases v <;> simp [chance]

variable [Fintype B] {u : B → ℝ}

theorem swap_weight (r : Dir I → ℝ) (u : B → ℝ) (p : Log B I) (w : Word B I) :
    (if Stopping.agrees p (swap p w) then law r u (swap p w) else 0) =
      prefixMass (draw r u) p * law r (quiet p.1 u) w := by
  by_cases h : Stopping.agrees p (swap p w)
  · rw [ite_eq_left h,law,law,prefixMass,← univ_inter p.1,← prod_ite_mem,univ_inter,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro b _
    by_cases hb : b ∈ p.1
    · rw [h b hb,ite_eq_left hb,quiet,ite_eq_left hb,zero_chance,
        ite_eq_left ((agrees_swap p w).mp h b hb),mul_one]
      rfl
    simp [quiet,swap,hb]
  rw [agrees_swap] at h
  push Not at h
  obtain ⟨b,hb,hw⟩ := h
  have hn : ¬ Stopping.agrees p (swap p w) := fun he => hw ((agrees_swap p w).mp he b hb)
  rw [ite_eq_right hn,law,prod_eq_zero (mem_univ b) (by rw [quiet,ite_eq_left hb,zero_chance,
    ite_eq_right hw]),mul_zero]

theorem swap_sum (r : Dir I → ℝ) (u : B → ℝ) (p : Log B I) (F : Word B I → ℝ) :
    ∑ w, (if Stopping.agrees p w then law r u w * F w else 0) =
      prefixMass (draw r u) p * ∑ w, law r (quiet p.1 u) w * F (swap p w) := by
  rw [← Equiv.sum_comp (replace p),Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_assoc,← swap_weight]
  change (if Stopping.agrees p (swap p w) then law r u (swap p w)*F (swap p w) else 0) = _
  rw [ite_mul,zero_mul]

end AH.Census.Group.Heat.Motion
