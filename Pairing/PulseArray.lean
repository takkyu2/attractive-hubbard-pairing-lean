module

public import Pairing.PulseUnion
public import Pairing.RewireTrack
public import Pairing.RowSet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reassembly of ordinary and forced moves on a prescribed set of intervals -/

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
def live (V : Finset (Block X I n)) (a f : κ → Strip X I (side n)) :
    ↥V ⊕ κ → Block X I n
  | .inl z => z.val
  | .inr i => .move (a i) (f i)

abbrev Still (T : Record X (side n)) (G : Finset (Strip X I (side n))) :=
  {z : Strip X I (side n) × Bool // z.1 ∈ G ∧ z.1.BoundedBy (finePins I T) z.2 z.2}

abbrev Part (T : Record X (side n)) (G : Finset (Strip X I (side n)))
    (V : Finset (Block X I n)) (κ : Type) := Still T G ⊕ (↥V ⊕ κ)

def array (T : Record X (side n)) (G : Finset (Strip X I (side n)))
    (V : Finset (Block X I n)) (a f : κ → Strip X I (side n)) :
    Part T G V κ → Block X I n
  | .inl z => .quiet z.val.1 z.val.2
  | .inr i => live V a f i

def forced (T : Record X (side n)) (G : Finset (Strip X I (side n)))
    (V : Finset (Block X I n)) (i : κ) : Part T G V κ := .inr (.inr i)

/-- Local data, with exactly one provider for each change of bit on an interval. -/
structure Assembly (T : Record X (side n)) (G : Finset (Strip X I (side n)))
    (V : Finset (Block X I n)) (a f : κ → Strip X I (side n)) : Prop where
  moving : ∀ z ∈ V, moves z
  valid : ∀ i, (live V a f i).valid (finePins I T)
  within : ∀ i s, (live V a f i).leg s → s ∈ G
  total : ∀ s ∈ G, (∃ p, s.BoundedBy (finePins I T) p p) ∨ ∃ i, (live V a f i).leg s
  single : ∀ i j s, (live V a f i).leg s → (live V a f j).leg s → i = j

local notation "𝓛" => live V a f
local notation "𝓐" => array T G V a f
local notation "𝓙" => forced (κ := κ) T G V

theorem forced_inj : Function.Injective 𝓙 :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

namespace Assembly
variable (g : Assembly T G V a f)
include g

theorem motion (i : ↥V ⊕ κ) : moves (𝓛 i) := by
  rcases i with i|i
  · exact g.moving _ i.property
  exact ⟨a i,f i,rfl⟩

theorem legs (s : Strip X I (side n)) : carried 𝓐 s ↔ s ∈ G := by
  constructor
  · rintro ⟨i,hi⟩
    rcases i with z|i
    · change s = z.val.1 at hi
      exact hi.symm ▸ z.property.1
    exact g.within i _ hi
  intro hs
  rcases g.total s hs with ⟨p,hp⟩|⟨i,hi⟩
  · exact ⟨.inl ⟨(s,p),hs,hp⟩,rfl⟩
  exact ⟨.inr i,hi⟩

theorem inj : Function.Injective 𝓐 := by
  rintro (i|i) (j|j) he
  · obtain ⟨h₁,h₂⟩ := Placed.quiet.inj he
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h₁ h₂))
  · obtain ⟨x,y,hx⟩ := g.motion j
    simp [array,hx] at he
  · obtain ⟨x,y,hx⟩ := g.motion i
    simp [array,hx] at he
  obtain ⟨x,y,hx⟩ := g.motion i
  have hj : 𝓛 j = .move x y := he.symm.trans hx
  exact congrArg Sum.inr (g.single i j x (by rw [hx]; exact .inl rfl)
    (by rw [hj]; exact .inl rfl))

theorem tiled : Tiled ℛ M 𝓐 := by
  refine tiled_of_pairs ?_ g.inj ?_
  · rintro (i|i)
    · exact i.property.2
    exact g.valid i
  rintro (i|i) (j|j) s d x y hi hj he <;> simp only [array] at hi hj <;> try contradiction
  apply congrArg Sum.inr
  rcases he with rfl|rfl
  · exact g.single i j s (by rw [hi]; exact .inl rfl) (by rw [hj]; exact .inl rfl)
  exact g.single i j d (by rw [hi]; exact .inr rfl) (by rw [hj]; exact .inr rfl)

end Assembly

end Pulse
end AH.Census.Group
