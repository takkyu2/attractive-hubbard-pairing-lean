module

public import Pairing.SocketBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mask expansion increases the cell radius by at most two reaches -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {A} {π : σ → Ω} {P : Finset Ω}
  {F : Ω → Z} {ρ : Z → Z → ℕ} {o : I → Z} {k h : ℕ}

def nearby (A : Socket I Y σ) (π : σ → Ω) (l : I → Pick Y) (F : Ω → Z)
    (ρ : Z → Z → ℕ) (o : I → Z) (k : ℕ) :=
  ∀ i x, A.owns π l i x → ρ (o i) (F x) ≤ k

theorem near_of (hr : Veil.Measure ρ)
    (hx : ∀ i, F (π (A.early i)) = o i)
    (hy : ∀ i, ρ (F (π (A.late (l i).y))) (o i) ≤ k)
    (hz : ∀ i z, (l i).s = some z →
      ρ (o i) (F (π (A.gain z))) ≤ k ∧ ρ (o i) (F (π (A.loss z))) ≤ k) :
    A.nearby π l F ρ o k := by
  rintro i x (rfl|rfl|⟨hn,h⟩)
  · rw [hx,hr.self]
    exact Nat.zero_le _
  · rw [hr.symm]
    exact hy i
  cases e : (l i).s with
  | none => exact (hn e).elim
  | some z =>
    rw [e] at h
    rcases h with rfl|rfl
    · exact (hz i z e).1
    exact (hz i z e).2

theorem nearby.width (hc : A.nearby π l F ρ o k) (hr : Veil.Measure ρ)
    {x y : Ω} (hx : A.owns π l i x) (hy : A.owns π l i y) :
    ρ (F x) (F y) ≤ 2*k := by
  rw [two_mul]
  exact (hr.tri _ (o i) _).trans (Nat.add_le_add ((hr.symm _ _).le.trans
    (hc _ _ hx)) (hc _ _ hy))

theorem nearby.radius [Fintype Ω] (hc : A.nearby π l F ρ o k) (hr : Veil.Measure ρ)
    {z : Z} (hp : ∀ x ∈ P, ρ z (F x) ≤ h) :
    ∀ x ∈ A.extend π l P, ρ z (F x) ≤ h+2*k := by
  intro x hx
  rcases (mem_filter.mp hx).2 with he|⟨j,hj,y,hy,he⟩
  · exact (hp x he).trans (Nat.le_add_right ..)
  exact (hr.tri _ (F y) _).trans (Nat.add_le_add (hp y hy) (hc.width hr he hj))

end Socket
end AH.Fibre.Lane
