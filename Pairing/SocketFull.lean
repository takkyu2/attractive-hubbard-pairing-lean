module

public import Pairing.SocketMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # At full occupancy the only imposed link is the physical one -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable [Fintype I] [Fintype σ] [DecidableEq σ]

theorem closed (r : I ≃ Y) (M : SqR σ) :
    (A.links (line r (shut I)) univ).value M = M.det^2 := by
  unfold Ends.value
  have hm : force M (A.links (line r (shut I)) univ).row
      (A.links (line r (shut I)) univ).col = M := by
    ext x y
    apply force_out
    rintro ⟨j,_⟩
    exact ((uses (mem_univ _)).mp j.property) rfl
  rw [hm]

omit [Fintype σ] [DecidableEq σ] in
theorem one {z : Bool} :
    needed (line r (cut i z)) univ j ↔ i = j := by
  rw [uses (mem_univ j)]
  by_cases h : i = j <;> simp [line,cut,h]

theorem opened (i : I) (z : Bool) (r : I ≃ Y) (M : SqR σ) :
    (A.links (line r (cut i z)) univ).value M =
      (force M (fun _ : Fin 1 => A.gain z) (fun _ => A.loss z)).det^2 := by
  let L := A.links (line r (cut i z)) univ
  have he : force M L.row L.col = force M (fun _ : Fin 1 => A.gain z) (fun _ => A.loss z) := by
    have hh (a : L.idx) : a.val = i := (one.mp a.property).symm
    have hu : Function.Injective L.row :=
      fun a b _ => Subtype.ext ((hh a).trans (hh b).symm)
    have hs : Injective (fun _ : Fin 1 => A.gain z) := fun _ _ _ => Subsingleton.elim _ _
    let p : L.idx := ⟨i,one.mpr rfl⟩
    have hr : L.row p = A.gain z := by simp [p,L,links,up,line,cut]
    have hc : L.col p = A.loss z := by simp [p,L,links,down,line,cut]
    ext x y
    by_cases hx : A.gain z = x
    · subst x
      rw [force_at M hs _ 0,← hr,force_at M hu _ p,hc]
    rw [force_out,force_out]
    · exact fun ⟨_,he⟩ => hx he
    rintro ⟨a,ha⟩
    exact hx (hr.symm.trans ((congrArg L.row (show p = a from Subtype.ext (hh a).symm)).trans ha))
  exact congrArg (fun H : SqR σ => H.det^2) he

end Socket
end AH.Fibre.Lane
