module

public import Pairing.SocketPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only the edited name can change a source port -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable [Fintype I] {A} {π : σ → Ω} {χ : σ → ℝ}

theorem port_sub (hs : ∀ j, j ≠ i → (j ∈ S ↔ j ∈ T))
    (hh : ∀ x, A.owns π l i (π x) → χ x = 0)
    {x y : σ} (hx : χ x ≠ 0)
    (he : (A.links l S).port x y) : (A.links l T).port x y := by
  obtain ⟨j,hj,hj₁,hj₂⟩ := (A.port l S x y).mp he
  have h₁ : j ≠ i := by
    rintro rfl
    exact hx (hh x (hj₁ ▸ (A.owners π hj).1))
  have ht := hs j h₁
  refine (A.port l T x y).mpr ⟨j,?_,?_,?_⟩
  · rwa [needed,← ht]
  · unfold up at hj₁ ⊢
    simp only [ht] at hj₁
    exact hj₁
  unfold down at hj₂ ⊢
  simp only [ht] at hj₂
  exact hj₂

theorem port_eq (hs : ∀ j, j ≠ i → (j ∈ S ↔ j ∈ T))
    (hh : ∀ x, A.owns π l i (π x) → χ x = 0)
    (x y : σ) (hx : χ x ≠ 0) :
    (A.links l S).port x y ↔ (A.links l T).port x y :=
  ⟨port_sub hs hh hx,port_sub (fun _ h => (hs _ h).symm) hh hx⟩

variable [Fintype Ω] {P : Finset Ω}

theorem exclusive.port_align (ha : A.exclusive π l)
    (hχ : ∀ x, χ x = if π x ∈ A.extend π l P then 0 else 1)
    {x y : σ} (he : (A.links l S).port x y) : χ x = χ y := by
  obtain ⟨j,hj,rfl,rfl⟩ := (A.port l S x y).mp he
  obtain ⟨hu,hv⟩ := A.owners π hj
  have ht : π (A.up l S j) ∈ A.extend π l P ↔ π (A.down l S j) ∈ A.extend π l P :=
    ⟨ha.align hu hv,ha.align hv hu⟩
  rw [hχ,hχ]
  simp only [ht]

end Socket
end AH.Fibre.Lane
