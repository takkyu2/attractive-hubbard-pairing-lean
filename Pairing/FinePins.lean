module

public import Pairing.SweepPositions
public import Pairing.PinKernel

/-! # The observable pins and active elementary gates on the expanded clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock Records

variable {N : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
  (I : Type) [Fintype I] (T : Record X N)

def finePins (s : Stamp N (width X I)) : Option (X × Bool) :=
  if h : ∃ i, pinSlot X I i = s then T h.choose else none

theorem fine_slot (u : Fin N) : finePins I T (pinSlot X I u) = T u := by
  have h : ∃ i, pinSlot X I i = pinSlot X I u := ⟨u,rfl⟩
  rw [finePins,dite_eq_left h,(pins_strict X I).injective h.choose_spec]

theorem fine_some {s : Stamp N (width X I)} {p : X × Bool} :
    finePins I T s = some p ↔ ∃ i, pinSlot X I i = s ∧ T i = some p := by
  constructor
  · intro h
    unfold finePins at h
    split at h
    · rename_i he; exact ⟨_,he.choose_spec,h⟩
    contradiction
  rintro ⟨i,rfl,hi⟩
  rwa [fine_slot]

theorem fine_zero : finePins I T 0 = none := by
  unfold finePins
  exact dite_eq_right (by rintro ⟨i,h⟩; exact Fin.succ_ne_zero _ h)

theorem fine_row (u : Fin N) (k : Fin (width X I)) :
    finePins I T (clock u k.castSucc) = if k = start X I then T u else none := by
  by_cases h : k = start X I
  · subst k; rw [ite_eq_left rfl]; exact fine_slot I T u
  rw [ite_eq_right h,finePins,dite_eq_right]
  rintro ⟨i,hi⟩
  exact h (Fin.castSucc_injective _ (stamp_inj.mp hi).2.symm)

theorem fine_blank (u : Fin N) : finePins I T (tick (width X I) u) = none := by
  rw [finePins,dite_eq_right]
  rintro ⟨i,hi⟩
  exact between i u _ hi

def service (s : Stamp N (width X I)) : Option (Index X I) :=
  if h : ∃ i l, T i = none ∧ gateSlot i (I := I) l = s then some h.choose_spec.choose else none

omit [AddCommGroup X] in
theorem serviced {s : Stamp N (width X I)} {l : Index X I} :
    service I T s = some l ↔ ∃ i, T i = none ∧ gateSlot i l = s := by
  unfold service
  split
  · rename_i h
    obtain ⟨ht,he⟩ := h.choose_spec.choose_spec
    constructor
    · intro hv
      rw [Option.some.inj hv] at he
      exact ⟨_,ht,he⟩
    rintro ⟨i,_,hi⟩
    exact congrArg some (gate_inj.mp (he.trans hi.symm)).2
  rename_i h
  exact iff_of_false (by simp) (fun ⟨i,ht,hi⟩ => h ⟨i,l,ht,hi⟩)

omit [AddCommGroup X] in
theorem serviced_row (u : Fin N) (k : Fin (width X I)) :
    service I T (clock u k.castSucc) = if T u = none then some (order X I k) else none := by
  split
  · rename_i h
    exact (serviced I T).mpr ⟨u,h,by simp [gateSlot]⟩
  rename_i h
  cases he : service I T (clock u k.castSucc) with
  | none => rfl
  | some l =>
    obtain ⟨i,ht,hi⟩ := (serviced I T).mp he
    obtain rfl := (stamp_inj.mp hi).1
    contradiction

end AH.Sweep
