module

public import Pairing.SocketPlanes
public import Pairing.SocketCommon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A mask tied across all unchanged auxiliary links in a single edit -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable [Fintype I] [Fintype Ω] {α : Type} {A} {π : σ → Ω} {χ : σ → ℝ}
  {u v : α → σ} {P : Finset Ω}

def covered (A : Socket I Y σ) (l : I → Pick Y) (S : Finset I) (u v : α → σ) :=
  ∀ i, needed l S i → (A.up l S i ∈ Set.range u ↔ A.down l S i ∈ Set.range v)

theorem covered.ends (h : A.covered l S u v) {x y : σ}
    (he : (A.links l S).port x y) : x ∈ Set.range u ↔ y ∈ Set.range v := by
  obtain ⟨j,hj,rfl,rfl⟩ := (A.port l S x y).mp he
  exact h j hj

local notation "L₀" => (line r w)

theorem Planes.tied (ha : (A.project π).Planes) (hw : singly w)
    (hs : ∀ j, j ≠ i → (j ∈ S ↔ j ∈ T))
    (hc : A.covered L₀ S u v) (hd : A.covered L₀ T u v)
    (hp : ∀ x, A.owns π L₀ i x → x ∈ P)
    (hχ : ∀ x, χ x = if π x ∈ A.extend π L₀ P then 0 else 1) :
    Ends.Tied (A.links L₀ S) (A.links L₀ T) u v χ := by
  have hx := ha.owned r hw
  have hy := ha.toDistinct.lift
  refine ⟨hy.up_inj hw _ _,hy.up_inj hw _ _,fun _ _ h => h.elim hc.ends hd.ends,
    fun _ _ h => h.elim (hx.port_align hχ) (hx.port_align hχ),?_⟩
  apply port_eq (π := π) hs
  intro x hu
  rw [hχ,ite_eq_left (A.included π L₀ P (hp _ hu))]

end Socket
end AH.Fibre.Lane
