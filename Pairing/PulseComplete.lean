module

public import Pairing.PulseResult
public import Pairing.LooseForce
public import Pairing.BalDim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Filling every prescribed hole in the full interval system -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}

variable {w w' : Node X I (side n)}
  {m : ℕ}

variable {l₀ l₁ : Included D₁ G → Strip X I (side n)}
  {l₂ l₃ : Included D₂ G → Strip X I (side n)}
local notation "𝓘" => Included D₁ G
local notation "𝓩" => array T G V l₀ l₁
local notation "h₆" => InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}

variable {l : ℕ} {W : Finset (Beacon.Label m X)} {p₀ : Bool → Beacon.Label m X}
  {b₀ H : ℝ} {M₀ : ℕ} {R : Finset (Coord n)} {i₀ : I}

variable (grid₀ : Spectral.Grid δ (side l))

namespace InteriorMove

open Filter

theorem all_slots (g : h₆) (hc : ∀ z, D₁.col z ∈ covered G) :
    ∃ j : D₁.idx → Part T G V 𝓘,
      Vacancies 𝓩 Λ j D₁.row D₁.col ∧
      ∀ i ∉ Set.range j, Piece.regular (Y^51) (pieces Λ 𝓩 i) := by
  let k : D₁.idx → 𝓘 := fun z => ⟨z,hc z⟩
  have hi : Function.Injective k := fun _ _ e => congrArg Subtype.val e
  refine ⟨fun z => forced T G V (k z),
    ⟨g.use.empty.distinct.comp hi,fun z => g.use.empty.gap (k z)⟩,?_⟩
  intro i he
  apply g.use.valid i
  rintro ⟨⟨j,hj⟩,rfl⟩
  exact he ⟨j,rfl⟩

theorem no_slots (g : h₆) (hc : ∀ _ : D₁.idx, False) :
    ∀ i, Piece.regular (Y^51) (pieces Λ 𝓩 i) := by
  intro i
  apply g.use.valid i
  rintro ⟨j,rfl⟩
  exact hc j.val

end InteriorMove

end Pulse
end AH.Census.Group
