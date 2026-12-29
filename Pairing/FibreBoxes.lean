module

public import Pairing.FibreWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Determinant flags grouped in pairwise disjoint collections of ordered pairs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Deck
variable (M : Deck u v p η)

variable (r : M.Perm)
local notation "ℓ" => (line r (shut M.I))
local notation "Ω₀" => (raw M.K (shut M.I) r)

theorem boxes {B : Type} [Fintype B] (U : B → Finset (M.I × M.I))
    (hd : ∀ b b', b ≠ b' → Disjoint (U b) (U b')) :
    M.toll r (fun _ z => ∀ b, ∃ e ∈ U b, z e = true) ≤
      M.norm r * ∏ b, ∑ e ∈ U b, 2*M.a e := by
  refine M.witnesses r U (fun e _ z => z e = true) (fun _ e => 2*M.a e) ?_
  intro i
  let j : B → M.I × M.I := fun b => i b
  have hj : Injective j := by
    intro b b' he
    exact Classical.byContradiction fun hn =>
      disjoint_left.mp (hd b b' hn) (i b).property (show j b ∈ U b' from he.symm ▸ (i b').property)
  have ht := M.ticket r (univ.image j)
  rw [prod_image hj.injOn] at ht
  refine le_trans (M.sub r ?_) ht
  intro t z hz e he
  obtain ⟨b,_,rfl⟩ := mem_image.mp he
  exact hz b

end Deck
end AH.Fibre
