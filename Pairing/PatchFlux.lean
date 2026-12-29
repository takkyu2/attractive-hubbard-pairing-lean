module

public import Pairing.PatchProtect

/-! # The required flux uses only the wiped record and two unordered endpoint sets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}

variable {O R : Set X} {φ' : Node X I (side n) → ℝ}

def cutFlux (O : Set X) (u : Stamp (side n) (Sweep.width X I)) (s : Strip X I (side n)) : ℝ :=
  if s.site ∈ O ∧ holdsAt s (u,s.site) then 1 else 0

def remainingFlux (φ : Node X I (side n) → ℝ) (O R : Set X) (v₁ v₂ : Fin (side n))
    (s : Strip X I (side n)) :=
  gradient φ s - (cutFlux R (π₀ v₂) s - cutFlux O (π₀ v₁) s)

omit [AddCommGroup X] in
theorem cutFlux.congr (h : s.site ∈ O ↔ s.site ∈ R) :
    cutFlux O u₀ s = cutFlux R u₀ s := by simp only [cutFlux,h]

theorem cutFlux.total [Fintype ι] {pieces : ι → Strip X I (side n)}
    (hi : Injective α) (ha : ∀ j, Pulse.shows I T (pieces j) (u₀,α j)) (hs : uncolored I T s) :
    cutFlux (Set.range α) u₀ s = ∑ j, Pulse.unit s (pieces j) := by
  have h (j) : Pulse.unit s (pieces j) = if holdsAt s (u₀,α j) then 1 else 0 :=
    (holdsAt.derivative hs (ha j).1 (ha j).2).symm.trans signal_slope
  simp only [h]
  by_cases he : s.site ∈ Set.range α
  · obtain ⟨j,hj⟩ := he
    rw [sum_eq_single j]
    · simp only [cutFlux,show s.site ∈ Set.range α from ⟨j,hj⟩,true_and,hj]
    · intro k _ hn
      exact ite_eq_right (fun hh => hn (hi ((holds_iff.mp hh).1.symm.trans hj.symm)))
    simp
  rw [sum_eq_zero,cutFlux,ite_eq_right (fun h => he h.1)]
  intro j _
  exact ite_eq_right (fun hh => he ⟨j,(holds_iff.mp hh).1.symm⟩)

end AH.Census.Group.Heat.Motion.Passage
