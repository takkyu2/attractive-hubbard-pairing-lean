module

public import Pairing.SweepFlow
public import Pairing.TransitionSign
public import Pairing.PinSpan

/-! # Individual matrix entries along an oriented edge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock Records

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {N : ℕ} {δ : I → X} (t U μ β : ℝ) {T : Record X N}
  {u v : Stamp N (width X I)} {x y : X}

theorem one_entry (hs : Simple δ) (T : Record X N) (u v : Stamp N (width X I)) (a : Arc X I) :
    lines δ t U μ β T (u,src δ a) (v,dst δ a) =
      if service I T u = some (.inl a) ∧ u = v then dt N*β*t else 0 := by
  cases h : service I T u with
  | none => simp [idle_line δ t U μ β u h]
  | some l =>
    rw [service_line _ _ _ _ _ _ h]
    cases l with
    | inl b =>
      by_cases he : b = a
      · subst b
        simp [tail,head,rate,spike,mul_assoc]
      have hn : src δ b = src δ a → dst δ b ≠ dst δ a :=
        fun h₁ h₂ => he (Strong.arc_unique hs h₂ h₁)
      by_cases h' : src δ b = src δ a
      · simp [tail,head,he,hn h',spike]
      simp [tail,h',he]
    | inr j =>
      by_cases he : j = src δ a
      · subst j
        simp [tail,head,spike,(Strong.arc_distinct hs a).symm]
      simp [tail,he]

theorem same_entry (hs : Simple δ) (T : Record X N) (u v : Stamp N (width X I)) (x : X) :
    lines δ t U μ β T (u,x) (v,x) =
      if service I T u = some (.inr x) ∧ u = v then dt N*β*(μ+U/2) else 0 := by
  cases h : service I T u with
  | none => simp [idle_line δ t U μ β u h]
  | some l =>
    rw [service_line _ _ _ _ _ _ h]
    cases l with
    | inl a =>
      by_cases he : src δ a = x
      · subst x
        simp [tail,head,spike,Strong.arc_distinct hs a]
      simp [tail,he]
    | inr j =>
      by_cases he : j = x
      · subst j
        simp [tail,head,rate,spike,mul_assoc]
      simp [tail,he]

theorem no_pin {p : X × Bool} (hp : finePins I T u = some p) : service I T u = none := by
  obtain ⟨i,rfl,hi⟩ := (fine_some I T).mp hp
  rw [pinSlot,serviced_row,hi,ite_eq_right (by simp)]

theorem link_time {δ : I → X} {t U μ β : ℝ}
    (h : lines δ t U μ β T (u,x) (v,y) ≠ 0) :
    u = v ∧ finePins I T u = none := by
  cases he : service I T u with
  | none => exact (h (idle_line _ _ _ _ _ _ he _ _)).elim
  | some l =>
    constructor
    · by_contra hn
      rw [service_line _ _ _ _ _ _ he] at h
      simp [spike,hn] at h
    cases hp : finePins I T u with
    | none => rfl
    | some p => rw [no_pin hp] at he; contradiction

end AH.Sweep
