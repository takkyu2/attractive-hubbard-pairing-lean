module

public import Pairing.PulseArray
public import Pairing.PhotoGate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same interval set gives the same columns and coarse support -/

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
local notation "𝓐" => array T G V a f

variable {a' f' : κ' → Strip X I (side n)}
local notation "𝓐₂" => array T' G V' a' f'
local notation "c₁" => position M 𝓐
local notation "c₂" => position M' 𝓐₂

namespace Assembly

variable (g : Assembly T G V a f)
include g

theorem columns (g' : Assembly T' G V' a' f') :
    Set.range c₁ = Set.range c₂ :=
  same_columns fun s => (g.legs s).trans (g'.legs s).symm

theorem area [Fintype κ] [Fintype κ'] (g' : Assembly T' G V' a' f')
    (he : sameClock T T') :
    spread I T 𝓐 univ = spread I T' 𝓐₂ univ :=
  same_spread he fun s => (g.legs s).trans (g'.legs s).symm

theorem size (hl : ∀ s ∈ G, (track T s).card ≤ 2*L) :
    Photo.short T 𝓐 L := by
  intro i
  cases hz : 𝓐 i with
  | quiet s p =>
    rw [quiet_foot]
    have hh := hl s ((g.legs s).mp ⟨i,by rw [hz]; rfl⟩)
    exact card_image_le.trans (by omega)
  | move s d =>
    rw [move_foot,quiet_foot,quiet_foot]
    have hh := hl s ((g.legs s).mp ⟨i,by rw [hz]; exact .inl rfl⟩)
    have hd := hl d ((g.legs d).mp ⟨i,by rw [hz]; exact .inr rfl⟩)
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

theorem extent [Fintype κ] {R : Finset (Fin (side n))} {P : Finset X}
    (hs : ∀ s ∈ G, s.site ∈ P) (ht : ∀ s ∈ G, track T s ⊆ R) :
    (spread I T 𝓐 univ).card ≤ P.card * R.card := by
  rw [Nat.mul_comm,← card_product]
  apply card_le_card
  rintro ⟨u,x⟩ h
  obtain ⟨s,hc,hu,rfl⟩ := (mem_spread u x).mp h
  have hm := (g.legs s).mp hc
  exact mem_product.mpr ⟨ht _ hm hu,hs _ hm⟩

end Assembly

end Pulse
end AH.Census.Group
