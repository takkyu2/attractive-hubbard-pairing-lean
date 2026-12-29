module

public import Pairing.Bundle

/-! # Disjoint locations suffice for combining the tiling and its exact row and column ranges -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Bundle
open GibbsTrace ArrayCore Strands

variable {X C : Type} {n : ℕ} {σ κ : C → Type}
  {A : ∀ c, σ c → Placed n X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X}
  {R : Pins n X} {L : SqR (Grid n X)} {c b : C}

def inside (V : C → Finset X) (A : ∀ c, σ c → Placed n X) :=
  ∀ c j, (A c j).lower.site ∈ V c ∧ (A c j).upper.site ∈ V c

theorem inside.target (h : inside V A) (j : σ c) (i : ((A c j).tile L).Port) :
    ((A c j).target L i).2 ∈ V c := by
  have hj := h c j
  revert i
  cases he : A c j with
  | quiet a p =>
    rw [he] at hj
    exact fun _ => hj.1
  | move a d =>
    rw [he] at hj
    rintro (i|i)
    · exact hj.2
    exact hj.1

theorem tiled (hr : ∀ c, Tiled R L (A c)) (h : inside V A)
    (hd : ∀ c b, c ≠ b → Disjoint (V c) (V b)) :
    Tiled R L (row A) := by
  refine ⟨fun j => (hr j.1).valid j.2,?_⟩
  rintro ⟨c,i⟩ ⟨b,j⟩ hn k q he
  by_cases hx : c = b
  · subst b
    exact (hr c).disjoint i j (fun hi => hn (congrArg (Sigma.mk c) hi)) k q he
  have hv := h.target (L := L) i k
  change (A c i).target L k = (A b j).target L q at he
  rw [he] at hv
  exact disjoint_left.mp (hd c b hx) hv (h.target (L := L) j q)

theorem columns {v : Grid n X} :
    v ∈ Set.range (position L (row A)) ↔ ∃ c, v ∈ Set.range (position L (A c)) := by
  constructor
  · rintro ⟨⟨⟨c,j⟩,p⟩,rfl⟩
    exact ⟨c,⟨j,p⟩,rfl⟩
  rintro ⟨c,⟨j,p⟩,rfl⟩
  exact ⟨⟨⟨c,j⟩,p⟩,rfl⟩

theorem rows {v : Grid n X} :
    v ∈ Set.range (origin L (row A)) ↔ ∃ c, v ∈ Set.range (origin L (A c)) := by
  constructor
  · rintro ⟨⟨⟨c,j⟩,p⟩,rfl⟩
    exact ⟨c,⟨j,p⟩,rfl⟩
  rintro ⟨c,⟨j,p⟩,rfl⟩
  exact ⟨⟨⟨c,j⟩,p⟩,rfl⟩

end AH.Wick.Clock.Bundle
