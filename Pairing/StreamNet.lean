module

public import Pairing.StreamColour
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer-valued incidence at a single physical interval -/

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
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓛" => live V a f

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

def unit (s d : Strip X I (side n)) : ℝ := if s = d then 1 else 0

def incidence (s : Strip X I (side n)) : Block X I n → ℝ
  | .quiet _ _ => 0
  | .move x y => unit s x - unit s y

omit [AddCommGroup X] in
theorem untouched (h : ¬ z.leg s) : incidence s z = 0 := by
  cases z with
  | quiet => rfl
  | move x y =>
    change ¬ (s = x ∨ s = y) at h
    simp [incidence,unit,not_or.mp h |>.1,not_or.mp h |>.2]

/-- This condition is independent of the values to be written at the pins. -/
structure Providers (G : Finset (Strip X I (side n))) (V : Finset (Block X I n))
    (a f : κ → Strip X I (side n)) : Prop where
  moving : ∀ z ∈ V, moves z
  distinct : ∀ i s d, live V a f i = .move s d → s ≠ d
  within : ∀ i s, (live V a f i).leg s → s ∈ G
  single : ∀ i j s, (live V a f i).leg s → (live V a f j).leg s → i = j

variable [Fintype κ]

def balance (V : Finset (Block X I n)) (a f : κ → Strip X I (side n))
    (s : Strip X I (side n)) :=
  (∑ z ∈ V, incidence s z) + ∑ i, (unit s (a i) - unit s (f i))

omit [AddCommGroup X] in
theorem accounting : balance V a f s = ∑ i, incidence s (𝓛 i) := by
  rw [Fintype.sum_sum_type,balance]
  congr 1
  exact (sum_attach V (incidence s)).symm

omit [AddCommGroup X] in
theorem no_provider (h : ¬∃ i, (𝓛 i).leg s) : balance V a f s = 0 := by
  rw [accounting]
  exact sum_eq_zero fun i _ => untouched (fun he => h ⟨i,he⟩)

namespace Providers
variable (g : Providers G V a f)
include g

omit [AddCommGroup X] in
theorem one {i : ↥V ⊕ κ} (hi : (𝓛 i).leg s) :
    balance V a f s = incidence s (𝓛 i) := by
  rw [accounting]
  refine sum_eq_single_of_mem i (mem_univ _) ?_
  exact fun j _ hn => untouched fun hj => hn (g.single _ _ _ hj hi)

omit [AddCommGroup X] in
theorem pair {i : ↥V ⊕ κ} (hi : 𝓛 i = .move s d) :
    balance V a f s = 1 ∧ balance V a f d = -1 := by
  have hn := g.distinct _ _ _ hi
  have hl := g.one (s := s) (i := i) (by rw [hi]; exact .inl rfl)
  have hr := g.one (s := d) (i := i) (by rw [hi]; exact .inr rfl)
  rw [hl,hr,hi]
  simp [incidence,unit,hn,Ne.symm hn]

end Providers

end Pulse
end AH.Census.Group
