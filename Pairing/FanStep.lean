module

public import Pairing.NetBill
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One-site expansion of a tube by translations of the background -/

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

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}
local notation "Δ₀" => (Option (Dir I))
local notation "r₁" => (4*d₀*R+1)

def inBox (Z : ℝ) (z : X) := ∃ i, project g i = z ∧ ∀ j, |(i j:ℝ)| ≤ Z

omit [NeZero L] [Fintype I] in
theorem project_step (v : Δ₀) : project g (hop v) = direction δ v := by
  apply g.lay.symm.injective
  rw [project,g.lay.symm_apply_apply]
  exact funext fun i => (project_hop g v i).symm

omit [Fintype I] in
theorem hop_le (v : Δ₀) (i : I) : |(hop v i:ℝ)| ≤ 1 := by
  cases v with
  | none => simp [hop,direction]
  | some j => rcases j with ⟨x,b⟩; cases b <;> by_cases h : x = i <;>
      simp [hop,direction,AH.offset,h]

omit [Fintype I] [NeZero L] in
theorem inBox.add_step (hz : inBox g Z z) (v : Δ₀) :
    inBox g (Z+1) (z+direction δ v) := by
  obtain ⟨i,rfl,hi⟩ := hz
  refine ⟨i+hop v,?_,fun j => ?_⟩
  · rw [← project_step g v]
    unfold project
    rw [← map_add]
    congr 1
    ext j
    simp
  rw [Pi.add_apply,Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (hi j) (hop_le _ _))

omit [Fintype I] [NeZero L] in
theorem inBox.neg (hz : inBox g Z z) : inBox g Z (-z) := by
  obtain ⟨i,rfl,hi⟩ := hz
  refine ⟨-i,?_,fun j => by simpa using hi j⟩
  unfold project
  rw [← map_neg]
  congr 1
  ext j
  simp

theorem miles_step (v : Δ₀) : mileage g (direction δ v) ≤ 1 := by
  rw [← project_step g v]
  have hh : ∑ i, (hop v i).natAbs ≤ 1 := by
    rcases v with _|⟨i,b⟩
    · simp [hop,direction]
    cases b <;> simp [hop,direction,AH.offset,apply_ite Int.natAbs]
  apply le_trans _ hh
  rw [mileage,project,g.lay.symm_apply_apply]
  exact sum_le_sum fun _ _ => int_dist _

theorem separated_step (hz : r₁ < (mileage g z:ℝ)) (v : Δ₀) :
    4*d₀*R < (mileage g (z+direction δ v):ℝ) := by
  have h := miles_plus g (z+direction δ v) (-direction δ v)
  rw [add_neg_cancel_right,miles_neg] at h
  have he := h.trans (Nat.add_le_add_left (miles_step g v) _)
  have hh := (Nat.cast_le (α := ℝ)).mpr he
  rw [Nat.cast_add,Nat.cast_one] at hh
  linarith only [hz,hh]

end AH.Census.Group.Heat.Motion
