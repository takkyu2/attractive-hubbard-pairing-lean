module

public import Pairing.StreamCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conservation per path cancels the unused endpoint sources of the initial state -/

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
local notation "𝓞" => overlay F₀ layer Z
local notation "𝓣" => paint I T₀ 𝓞

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}
local notation "A₀" => C₀.links ℓ Z
local notation "A₁" => C₀.links ℓ ∅
local notation "𝓥" => joinMoves base parts Z

local notation "ℓ₀" => Fibre.line g₀ y₀
local notation "τₛ" => balance 𝓥 (Ends.row A₀) (Ends.col A₀) s
local notation "τ₀" => balance base (Ends.row A₁) (Ends.col A₁) s

def pathNet (C : Socket ι Ω (Strip X I (side n))) (ℓ : ι → Pick Ω)
    (s : Strip X I (side n)) (i : ι) (V : Finset (Block X I n)) :=
  (∑ z ∈ V, incidence s z) + (central C ℓ s i - pending C ℓ s i)

variable [Fintype ι]

omit [AddCommGroup X] in
theorem accounting_split (h : separate base parts Z) :
    τₛ = τ₀ + ∑ i ∈ Z, pathNet C₀ ℓ s i (parts i) := by
  rw [balance,balance,terminal_sum,terminal_sum (Z := ∅),sum_empty,add_zero,h.total]
  simp only [pathNet,sum_add_distrib]
  ring

omit [AddCommGroup X] in
theorem placed_iff (h : separate base parts Z)
    (hp : ∀ i ∈ Z, gradient (layer i) s = pathNet C₀ ℓ s i (parts i)) :
    gradient 𝓞 s = τₛ ↔ gradient F₀ s = τ₀ := by
  rw [net,accounting_split h,sum_congr rfl hp,add_left_inj]

omit [AddCommGroup X] in
theorem base_net [Fintype Ω] :
    balance base (C₀.links ℓ₀ ∅).row (C₀.links ℓ₀ ∅).col s =
      (∑ z ∈ base, incidence s z) + ((∑ y, unit s (C₀.late y)) - ∑ i, unit s (C₀.early i)) := by
  rw [balance,terminal_sum,sum_empty,add_zero]
  simp only [pending,Fibre.line,sum_sub_distrib]
  rw [Equiv.sum_comp g₀ (fun y => unit s (C₀.late y))]

theorem reconstruct (h : separate base parts Z)
    (hp : ∀ s ∈ G, ∀ i ∈ Z, gradient (layer i) s = pathNet C₀ ℓ s i (parts i))
    (hb : ∀ s ∈ G, gradient F₀ s = balance base (Ends.row A₁) (Ends.col A₁) s)
    (hg : ∀ s ∈ G, uncolored I T₀ s) (hv : Clear I T₀ F₀ layer Z)
    (hm : Providers G 𝓥 (Ends.row A₀) (Ends.col A₀)) :
    Assembly 𝓣 G 𝓥 (Ends.row A₀) (Ends.col A₀) :=
  hm.produce hg hv.bits fun s hs => (placed_iff h (hp s hs)).mpr (hb s hs)

theorem erase (h : separate base parts Z)
    (hp : ∀ s ∈ G, ∀ i ∈ Z, gradient (layer i) s = pathNet C₀ ℓ s i (parts i))
    (hv : Clear I T₀ F₀ layer Z) (hm : Assembly 𝓣 G 𝓥 (Ends.row A₀) (Ends.col A₀)) :
    ∀ s ∈ G, gradient F₀ s = balance base (Ends.row A₁) (Ends.col A₁) s :=
  fun s hs => (placed_iff h (hp s hs)).mp (hm.conservation (paint_pins hv.bits) hs)

end Pulse
end AH.Census.Group
