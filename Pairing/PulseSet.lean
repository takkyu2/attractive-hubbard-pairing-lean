module

public import Pairing.PulseWindow
public import Pairing.LooseBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Accounting for ordinary moves without choosing an order of the forced links -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

def moves (z : Block X I n) := ∃ s d, z = .move s d

def ordinary (A : σ → Block X I n) (r : κ → σ) :=
  (univ.filter fun i => i ∉ Set.range r ∧ moves (A i)).image A

def wages (M : SqR (Node X I (side n))) (z : Block X I n) := 2*Real.log (z.tile M).volume

local notation "𝓡" => ordinary A r

omit [AddCommGroup X] in
theorem belongs : z ∈ 𝓡 ↔ moves z ∧ ∃ i, i ∉ Set.range r ∧ A i = z := by
  simp only [ordinary,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,⟨hi,hm⟩,rfl⟩
    exact ⟨hm,i,hi,rfl⟩
  rintro ⟨hm,i,hi,rfl⟩
  exact ⟨i,⟨hi,hm⟩,rfl⟩

theorem wages_sum (h : Tiled ℛ M A) (r : κ → σ) :
    ∑ z ∈ ordinary A r, wages M z =
      2*(∑ i ∈ univ.filter fun i => i ∉ Set.range r, Real.log (pieces M A i).volume) := by
  have hi : Function.Injective A := fun _ _ he => h.enters_inj (congrArg Placed.enters he)
  rw [ordinary,sum_image hi.injOn,mul_sum]
  simp only [sum_filter,ite_and,wages,pieces]
  apply sum_congr rfl
  intro i _
  cases A i with
  | quiet a p => simp [moves,Placed.tile,Piece.volume]
  | move a b => simp [moves]

theorem quote [LinearOrder σ] [Fintype κ] (h : Tiled ℛ Λ A) (r : κ → σ) :
    2*Beacon.quoteCost δ t U μ β T A r =
      (∑ z ∈ ordinary A r, wages Λ z) + 2*mainCost δ t U μ β T A := by
  rw [wages_sum h,Beacon.quoteCost,mul_add]
  congr 3
  ext
  simp only [mem_filter]

end Pulse
end AH.Census.Group
