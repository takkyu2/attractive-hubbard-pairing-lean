module

public import Pairing.SocketFlux
public import Pairing.SocketMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A determinant criterion for the mixed costs on a feasible face -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {R : Type} [Fintype R]
  (W : I → Pick Y → X → ℝ) (G : Graph I (Pick Y) X R)
  (M : (I → Pick Y) → (I → X) → Finset I → SqR σ)
  {f f' : I → X}

variable [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "L₀" => (line r w)
local notation "V₀" => (correction A W G M)

variable {A W G M}
  (ha : A.Distinct) (hw : singly w)
local notation "V₁" => V₀ L₀ f
local notation "P₀" => (price W G L₀ f)
local notation "Φ" => (fun U => Real.log (Ends.value (links A L₀ U) (M L₀ f U)))

variable {q b y ε : ℝ} {D k : ℕ} {ρ : Z → Z → ℕ} {o : I → Z}

def viable (W : I → Pick Y → X → ℝ) (l : I → Pick Y) :=
  ∀ i, ∃ x, W i (l i) x ≠ 0

def incidentRange (G : Graph I (Pick Y) X R) (ρ : Z → Z → ℕ) (o : I → Z) (D : ℕ) :=
  ∀ e, ρ (o (G.left e)) (o (G.right e)) ≤ D

omit [Fintype R] [Fintype I] in
theorem incidentRange.apart (hg : incidentRange G ρ o D) (hr : Veil.Measure ρ)
    (hd : D < ρ (o i) (o j)) : separate G i j := by
  intro e
  have he := hg e
  constructor
  · intro h₁ h₂
    rw [h₁,h₂] at he
    exact not_lt_of_ge he hd
  intro h₁ h₂
  rw [h₁,h₂,hr.symm] at he
  exact not_lt_of_ge he hd

include ha hw
theorem costs (hr : Veil.Measure ρ) (hg : incidentRange G ρ o D) (hb : Margin q b y ε D k)
    (h₁ : ∀ i ∈ T, ∀ S ⊆ T, i ∉ S →
      |Roll.change Φ i S - Roll.change P₀ i S| ≤ ε)
    (h₂ : ∀ i ∈ T, ∀ j ∈ T, ∀ S ⊆ T, i ≠ j → i ∉ S → j ∉ S →
      D < ρ (o i) (o j) → |Φ (insert i (insert j S)) - Φ (insert i S) -
        Φ (insert j S) + Φ S| ≤ 1/y^800/b^(ρ (o i) (o j) - D)) :
    BoundedOn (allowance ρ o q k) V₁ T := by
  refine hb.bound hr ?_ ?_
  · intro i hi S hs he
    rw [first ha hw]
    exact h₁ i hi S hs he
  intro i hi j hj S hs hne hx hz hd
  rw [second ha hw hx hne (hg.apart hr hd)]
  exact h₂ i hi j hj S hs hne hx hz hd

end Socket
end AH.Fibre.Lane
