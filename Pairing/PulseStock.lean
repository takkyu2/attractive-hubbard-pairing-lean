module

public import Pairing.PulseSize
public import Pairing.PulseDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inheritance from any initial tiling including a prepared scan -/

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
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓛" => live V a f
local notation "𝓐" => array T G V a f

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}
local notation "Λ₀" => lines δ t U μ β T₀
def stock (A : σ → Block X I n) := univ.filter (carried A)

local notation "𝓐₀" => array T (stock A) V a f
local notation "r₀" => origin Λ₀ A
local notation "c₀" => position Λ₀ A
local notation "r₃" => origin Λ 𝓐₀
local notation "c₃" => position Λ 𝓐₀

omit [AddCommGroup X] [Fintype σ] in
theorem mem_stock : s ∈ stock A ↔ carried A s := by simp [stock]

namespace Assembly
variable (g : Assembly T (stock A) V a f)
include g

omit [Fintype σ] in
theorem from_stock (s : Strip X I (side n)) : carried A s ↔ carried 𝓐₀ s :=
  mem_stock.symm.trans (g.legs s).symm

omit g [Fintype σ] in
theorem small (hs : Photo.short T₀ A L) (he : sameClock T₀ T)
    (hv : ∀ i, (foot I T (𝓛 i)).card ≤ 4*L) : Photo.short T 𝓐₀ L := by
  rintro (z|i)
  · rw [← he.foot_eq]
    exact leg_le (p := z.val.2) (mem_stock.mp z.property.1) hs
  exact hv i

variable [Fintype κ]

theorem holds (hs : Tiled (finePins I T₀) Λ₀ A) (he : sameClock T₀ T)
    (hd : changesIn I T₀ T χ) (hp : deep δ T₀ r₀ c₀ L k₀ χ) :
    Set.range r₀ = Set.range r₃ ∧ Set.range c₀ = Set.range c₃ ∧
      deep δ T r₃ c₃ L k₀ χ :=
  retile hs g.tiled hp he hd g.from_stock

theorem covers (he : sameClock T₀ T) :
    spread I T₀ A univ = spread I T 𝓐₀ univ :=
  same_spread he g.from_stock

end Assembly

end Pulse
end AH.Census.Group
