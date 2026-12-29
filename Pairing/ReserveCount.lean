module

public import Pairing.ScopeBase

/-! # Counting the usable closed assignments by their arrival cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane.Frame
open Function Label Roll QXY.Ray

variable {C : Type} (L : Frame C) {a b : ℝ} {r : L.Perm} {site : L.I → C}

theorem reserve_count (ha : ∀ i, L.good a b i) (hg : ∀ i, L.G i (site i))
    (hd : ∀ i, L.d (r i) = site i) (o : C) :
    L.reserve a b r o = ((univ.filter fun i => site i = o).card : ℝ) := by
  have he (i : L.I) : Label.near (fun j x => L.good a b j ∧ L.G j x) L.d (shut L.I) r i o ↔
      site i = o := by
    rw [Label.near,hd]
    exact ⟨fun h => h.2.2.symm,fun h => ⟨rfl,⟨ha i,hg i⟩,h.symm⟩⟩
  unfold reserve supply
  simp only [bit,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end AH.Fibre.Lane.Frame
