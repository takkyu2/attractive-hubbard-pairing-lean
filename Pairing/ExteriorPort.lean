module

public import Pairing.ExteriorRecord
public import Pairing.EndsNet

/-! # In a full singly cut assignment only the orientation of the gate affects raised links -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label GibbsTrace Wick.Clock Census.Group.Heat.Motion.Passage

variable {ι Y σ : Type} [Fintype ι] {D : Socket ι Y σ} {r : ι ≃ Y} {w : ι → Option Bool}
  {mode : Option Bool} {x y : σ}
local notation "𝕷" => Socket.links D (line r w) univ

def openMatrix (gain loss : Bool → σ) (mode : Option Bool) (M : SqR σ) (u : ℝ) : SqR σ :=
  Matrix.of fun x y => M x y +
    if ∃ z, mode = some z ∧ gain z = x ∧ loss z = y then u else 0

theorem full_port (hg : gateUsed w univ mode) : (𝕷).port x y ↔
    ∃ z, mode = some z ∧ D.gain z = x ∧ D.loss z = y := by
  rw [Socket.port]
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    have hn : w i ≠ none := (Socket.uses (mem_univ i)).mp hi
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hn
    refine ⟨z,(hg z).mp ⟨i,mem_univ _,hz⟩,?_⟩
    simpa [Socket.up,Socket.down,line,hz] using And.intro hx hy
  rintro ⟨z,hz,rfl,rfl⟩
  obtain ⟨i,hi,he⟩ := (hg z).mpr hz
  exact ⟨i,by simp [Socket.needed,line,he],by simp [Socket.up,line,he],by simp [Socket.down,line,he]⟩

theorem full_put (hw : singly w) (hg : gateUsed w univ mode)
    (M : SqR σ) (u : ℝ) : Ends.put 𝕷 M u = openMatrix D.gain D.loss mode M u := by
  have he : Injective (Ends.row 𝕷) := by
    intro i j _
    exact Subtype.ext (singly.unique hw ((Socket.uses (mem_univ i.val)).mp i.property)
      ((Socket.uses (mem_univ j.val)).mp j.property))
  ext x y
  rw [Ends.apply_port he]
  simp only [openMatrix,Matrix.of_apply,full_port hg]

end AH.Fibre.Lane
