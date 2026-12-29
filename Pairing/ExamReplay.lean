module

public import Pairing.ExamRead

/-! # Recorded values recover every test and exactly the same set of inspected rows -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function Fibre

variable {I A Ω R : Type} {z w v : Ω} {r : R} {i : I}

namespace Exam
variable (H : Exam I A Ω R)

variable {H}

theorem of_same (hk : H.key z = H.key w) : H.follows z w := by
  intro i hi
  have hh := congrFun hk i
  by_cases hw : H.reads w i
  · simpa [key,snap,hi,hw] using hh
  simp [key,snap,hi,hw] at hh

variable [Fintype I]

theorem still (hf : H.follows z w) (hz : H.success z) (hw : H.allowed w) : H.success w := by
  intro r
  by_contra he
  obtain ⟨i,hi,hn,_⟩ := first hw he (show z ≠ w from fun h => he (h ▸ hz r))
  exact hn (hf i (.inr ⟨r,hi⟩))

theorem repeat_test (hf : H.follows z w) (hz : H.success z)
    (r : R) (i : I) : H.suspect z r i ↔ H.suspect w r i := by
  refine ⟨fun h => forced h hf,?_⟩
  rintro ⟨v,hv,he,ha⟩
  obtain ⟨j,hj,hn,hm⟩ := first hv he (show z ≠ v from fun h => he (h ▸ hz r))
  apply nearer hj
  exact le_of_not_gt fun h => hn ((hf j (.inr ⟨r,hj⟩)).trans (ha j h))

theorem repeat_key (hf : H.follows z w) (hz : H.success z) : H.key z = H.key w := by
  funext i
  have hh : H.reads z i ↔ H.reads w i :=
    or_congr_right (exists_congr fun r => repeat_test hf hz r i)
  by_cases hi : H.reads z i
  · simp only [key,snap,ite_eq_left hi,ite_eq_left (hh.mp hi),hf i hi]
  simp only [key,snap,ite_eq_right hi,ite_eq_right (mt hh.mpr hi)]

theorem recorded (hz : H.success z) (hw : H.allowed w) :
    H.follows z w ↔ H.key z = H.key w ∧ H.success w :=
  ⟨fun hf => ⟨repeat_key hf hz,still hf hz hw⟩,fun h => of_same h.1⟩

end Exam
end AH.Roll
