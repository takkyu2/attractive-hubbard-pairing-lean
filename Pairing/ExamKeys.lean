module

public import Pairing.ExamReplay

/-! # Partitioning a designated sector and retaining only the represented fibres in other sectors -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function Fibre

variable {I A Ω R : Type} {z w v : Ω} {r : R} {i : I}

namespace Exam
variable (H : Exam I A Ω R)

variable (P : Ω → Prop)

def listed (k : I → Option A) := ∃ z, H.allowed z ∧ P z ∧ H.success z ∧ H.key z = k

abbrev Key := {k : I → Option A // H.listed P k}

def witness (k : H.Key P) := k.property.choose

theorem spec (k : H.Key P) : H.allowed (H.witness P k) ∧ P (H.witness P k) ∧
    H.success (H.witness P k) ∧ H.key (H.witness P k) = k.val := k.property.choose_spec

variable {H P}

theorem listed_mem (hz : H.allowed z) (hp : P z) (hs : H.success z) : H.listed P (H.key z) :=
  ⟨z,hz,hp,hs,rfl⟩

variable [Fintype I]

theorem matching (hz : H.allowed z) (k : H.Key P) :
    H.follows (H.witness P k) z ↔ k.val = H.key z ∧ H.success z := by
  have hs := H.spec P k
  rw [recorded hs.2.2.1 hz,hs.2.2.2]

variable [Fintype A]

theorem mass {a : ℝ} (P : Ω → Prop) (ha : a ≠ 0 → H.allowed z) :
    (∑ k : H.Key P, if H.follows (H.witness P k) z then a else 0) =
      if H.success z ∧ H.listed P (H.key z) then a else 0 := by
  by_cases h : a = 0
  · simp [h]
  have hz := ha h
  by_cases hh : H.success z ∧ H.listed P (H.key z)
  · let k : H.Key P := ⟨_,hh.2⟩
    rw [ite_eq_left hh,sum_eq_single k]
    · exact ite_eq_left ((matching hz k).mpr ⟨rfl,hh.1⟩)
    · exact fun j _ hn => ite_eq_right fun hr => hn (Subtype.ext ((matching hz j).mp hr).1)
    simp
  rw [ite_eq_right hh]
  refine sum_eq_zero fun j _ => ite_eq_right fun hr => ?_
  obtain ⟨he,hs⟩ := (matching hz j).mp hr
  exact hh ⟨hs,he ▸ j.property⟩

end Exam
end AH.Roll
