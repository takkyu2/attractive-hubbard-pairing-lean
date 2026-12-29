module

public import Pairing.PulseRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting the interior forced links by the fixed set of covered columns -/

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
local notation "𝓒" => Set.range (position M A)

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}
local notation "𝓡" => ordinary A r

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


abbrev Included (D : Ends (Node X I (side n))) (G : Finset (Strip X I (side n))) :=
  {z : D.idx // D.col z ∈ covered G}

structure InteriorMove (δ : I → X) (t U μ β : ℝ) (T₀ T : Record X (side n))
    (G : Finset (Strip X I (side n))) (V : Finset (Block X I n))
    (D : Ends (Node X I (side n))) (a f : Included D G → Strip X I (side n))
    (L : ℕ) : Prop where
  use : Dressing δ t U μ β T₀ T G V a f (fun i => D.row i.val) (fun i => D.col i.val) L
  outer : ∀ i, edge G (D.row i) → D.col i ∈ covered G

variable {l₀ l₁ : Included D₁ G → Strip X I (side n)}
  {l₂ l₃ : Included D₂ G → Strip X I (side n)}
local notation "𝓘" => Included D₁ G
local notation "𝓩" => array T G V l₀ l₁
local notation "𝓚" => forced (κ := Included D₁ G) T G V
local notation "𝓡₀" => origin Λ 𝓩
local notation "𝓒₀" => position Λ 𝓩
local notation "𝓓₀" => D₁.sub 𝓡₀

namespace InteriorMove

variable (g : InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L)
include g

theorem internal (i : D₁.idx) : D₁.col i ∈ covered G ↔ D₁.row i ∈ Set.range 𝓡₀ := by
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := g.use.empty.sources ⟨i,hi⟩
    exact ⟨⟨𝓚 ⟨i,hi⟩,j⟩,hj⟩
  exact fun h => g.outer _ (g.use.build.outside h)

theorem slots :
    ∃ j : (𝓓₀).idx → Part T G V 𝓘,
      Vacancies 𝓩 Λ j (𝓓₀).row (𝓓₀).col ∧
      (∀ i ∉ Set.range j, Piece.regular (Y^51) (pieces Λ 𝓩 i)) ∧
      ordinary 𝓩 j = V := by
  obtain ⟨j,hj,he⟩ := Vacancies.from_columns (C := D₁) g.use.empty g.internal
  refine ⟨j,hj,?_,?_⟩
  · rw [he]
    exact g.use.valid
  refine Eq.trans ?_ g.use.build.recover
  ext z
  rw [belongs,belongs,he]

theorem closed {x y : Node X I (side n)} (hp : D₁.port x y) :
    x ∈ Set.range 𝓡₀ ↔ y ∈ Set.range 𝓒₀ := by
  obtain ⟨i,rfl,rfl⟩ := hp
  rw [g.use.build.cols]
  exact (g.internal i).symm

end InteriorMove

end Pulse
end AH.Census.Group
