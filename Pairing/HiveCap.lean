module

public import Pairing.HiveBasis

/-! # Aggregate seed cap for cells meeting at most one inspected region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

variable {C : Type} [Fintype C] [Nonempty C] {Y P V : C → Finset X}
    {S B : C → Finset (Label m X)}
    {a₁ a₂ z₀ : Fin (side n)} {p : C → X → ℝ}
    {E E' : Finset (Record X (side n))} {φ : C → X → Record X (side n) → ℝ}
    {θ r q A : ℝ} {s : C → ℝ} {d : ℕ} [NeZero d]

open Census.Group.Excess Census.Group.Heat

def distinctCells (G : Spectral.Grid δ (side w)) (d : ℕ) [NeZero d] (Y : C → Finset X) :=
  ∀ x c b y, y ∈ Y c → Swarm.Covers G d x y →
    ∀ z, z ∈ Y b → Swarm.Covers G d x z → c = b

variable {l : ℕ} {z : Fin l ↪ X}

omit [Fintype C] in
theorem list_cap
    (hd : distinctCells G d Y) (hp : ∀ c, P c ⊆ Y c)
    (hl : present E φ P) (hz : ∀ j, ∃ c, z j ∈ P c)
    (ho : ∀ T ∈ E, ∀ c, ∀ j ∈ Y c, φ c j T ≠ 0 → Wick.Clock.onSpan (finePins I T) (pinSlot X I z₀) j)
    (hc : ∀ T ∈ E, ∀ c, capped G (Y c) z₀ d A T) : localCap G z d A := by
  obtain ⟨T,hT,hφ⟩ := hl
  intro x
  let F := univ.filter fun j => Swarm.Covers G d x (z j)
  rcases F.eq_empty_or_nonempty with he|⟨j,hj⟩
  · obtain ⟨c⟩ := ‹Nonempty C›
    change (F.card:ℝ) ≤ A
    rw [he,card_empty,Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans (hc T hT c x)
  obtain ⟨c,hj'⟩ := hz j
  apply le_trans _ (hc T hT c x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn z _ z.injective.injOn
  intro i hi
  obtain ⟨b,hi'⟩ := hz i
  have hb := hd x c b _ (hp c hj') (mem_filter.mp hj).2 _ (hp b hi') (mem_filter.mp hi).2
  subst b
  exact mem_filter.mpr ⟨hp c hi',(mem_filter.mp hi).2,ho T hT c _ (hp c hi') (hφ c _ hi')⟩

omit [Fintype I] [AddCommGroup X] [Fintype C] [Nonempty C] in
theorem split_faces {e : Fin l ≃ (Σ c, ↥(P c))} {v w' : Fin l → Fin (side n)}
    (hl : l ≤ Fintype.card X) (hf : nearFaces a₁ a₂ v w') (c : C) :
    slack a₁ a₂ (Fintype.card X) (fun j => unpack e _ v c j) (fun j => unpack e _ w' c j) := by
  exact ⟨fun j => ⟨(hf.1 _).1,((hf.1 (e.symm ⟨c,j⟩)).2.trans (by omega))⟩,
    fun j => ⟨(hf.2 _).1,((hf.2 (e.symm ⟨c,j⟩)).2.trans (by omega))⟩⟩

end AH.Sweep.Panel.Collection
