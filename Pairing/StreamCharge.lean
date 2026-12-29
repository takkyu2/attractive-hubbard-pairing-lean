module

public import Pairing.StreamOverlay
public import Pairing.Socket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separating the incidences of the ordinary moves and of the auxiliary end links -/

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

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}
local notation "I₀" => Socket.needed ℓ Z
local notation "A₀" => C₀.links ℓ Z
local notation "𝓥" => joinMoves base parts Z

theorem sum_over {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ∑ i : {x // p x}, f i.val = ∑ i, if p i then f i else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp : ∀ x, x ∈ univ.filter p ↔ p x) f).symm

omit [AddCommGroup X] in
theorem separate.total (h : separate base parts Z) (v : Block X I n → ℝ) :
    ∑ z ∈ 𝓥, v z = (∑ z ∈ base, v z) + ∑ i ∈ Z, ∑ z ∈ parts i, v z := by
  have hd : Disjoint base (Z.biUnion parts) := by
    rw [disjoint_left]
    intro z hz hv
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (h.1 i hi) hz he
  rw [joinMoves,sum_union hd,sum_biUnion]
  exact fun _ hi _ hj hn => h.2 _ hi _ hj hn

def pending (C : Socket ι Ω (Strip X I (side n))) (ℓ : ι → Pick Ω)
    (s : Strip X I (side n)) (i : ι) :=
  unit s (C.late (ℓ i).y) - unit s (C.early i)

def central (C : Socket ι Ω (Strip X I (side n))) (ℓ : ι → Pick Ω)
    (s : Strip X I (side n)) (i : ι) :=
  if (ℓ i).s ≠ none then
    unit s (C.gain ((ℓ i).s.getD false)) - unit s (C.loss ((ℓ i).s.getD false))
  else 0

variable [Fintype ι]

omit [AddCommGroup X] in
theorem terminal_sum :
    (∑ i, (unit s ((A₀).row i) - unit s ((A₀).col i))) =
      (∑ i, pending C₀ ℓ s i) + ∑ i ∈ Z, (central C₀ ℓ s i - pending C₀ ℓ s i) := by
  change (∑ i : {x // I₀ x}, (unit s (C₀.up ℓ Z i.val) - unit s (C₀.down ℓ Z i.val))) = _
  rw [sum_over I₀ (fun i => unit s (C₀.up ℓ Z i) - unit s (C₀.down ℓ Z i))]
  have hx (f : ι → ℝ) : ∑ i ∈ Z, f i = ∑ i, if i ∈ Z then f i else 0 := by
    rw [← sum_filter]
    simp
  rw [hx (fun i => central C₀ ℓ s i - pending C₀ ℓ s i),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Z
  · simp [Socket.needed,hi,central,Socket.up,Socket.down]
  simp [Socket.needed,hi,pending,Socket.up,Socket.down]

end Pulse
end AH.Census.Group
