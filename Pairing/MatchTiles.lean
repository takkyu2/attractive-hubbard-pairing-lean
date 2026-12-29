module

public import Pairing.PanelTrack
public import Pairing.PanelCost
public import Pairing.GroupedLinks

/-! # Partitions of the same set of intervals into static, hopping and cut tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

variable {X σ τ : Type} {n : ℕ} {L H : SqR (Grid n X)} {R : Pins n X}
  {A : σ → Placed n X} {B : τ → Placed n X}

def Placed.leg (a : Span n X) : Placed n X → Prop
  | .quiet s _ => a = s
  | .move s d => a = s ∨ a = d

def carried (A : σ → Placed n X) (a : Span n X) := ∃ i, (A i).leg a

theorem Placed.leg_iff (P : Placed n X) (L : SqR (Grid n X)) (v : Grid n X) :
    (∃ i, P.target L i = v) ↔ ∃ s, P.leg s ∧ ∃ i, s.pos i = v := by
  cases P with
  | quiet s p =>
    constructor
    · exact fun h => ⟨s,rfl,h⟩
    rintro ⟨s',rfl,h⟩
    exact h
  | move s d =>
    constructor
    · rintro ⟨i,rfl⟩
      change Span.JoinedIdx s d at i
      cases i with
      | inl i => exact ⟨s,Or.inl rfl,i,rfl⟩
      | inr i => exact ⟨d,Or.inr rfl,i,rfl⟩
    rintro ⟨s',h,⟨i,hi⟩⟩
    change s' = s ∨ s' = d at h
    rcases h with rfl|rfl
    · exact ⟨Sum.inl i,hi⟩
    exact ⟨Sum.inr i,hi⟩

theorem carried_iff (A : σ → Placed n X) (L : SqR (Grid n X)) (v : Grid n X) :
    v ∈ Set.range (position L A) ↔ ∃ s, carried A s ∧ ∃ i, s.pos i = v := by
  constructor
  · rintro ⟨⟨j,k⟩,hj⟩
    obtain ⟨s,hs,hk⟩ := ((A j).leg_iff L v).mp ⟨k,hj⟩
    exact ⟨s,⟨j,hs⟩,hk⟩
  rintro ⟨s,⟨j,hs⟩,hk⟩
  obtain ⟨k,hj⟩ := ((A j).leg_iff L v).mpr ⟨s,hs,hk⟩
  exact ⟨⟨j,k⟩,hj⟩

theorem same_columns (h : ∀ s, carried A s ↔ carried B s) :
    Set.range (position L A) = Set.range (position H B) := by
  ext v
  simp only [carried_iff,h]

theorem ArrayCore.Tiled.unique_leg (h : Tiled R L A) {i j : σ} {s : Span n X}
    (hi : (A i).leg s) (hj : (A j).leg s) : i = j := by
  obtain ⟨a,ha⟩ := ((A i).leg_iff L _).mpr ⟨s,hi,0,rfl⟩
  obtain ⟨b,hb⟩ := ((A j).leg_iff L _).mpr ⟨s,hj,0,rfl⟩
  exact congrArg Sigma.fst (h.column_inj (a₁ := ⟨i,a⟩) (a₂ := ⟨j,b⟩) (ha.trans hb.symm))

theorem tiled_of_pairs (hv : ∀ i, (A i).valid R) (ha : Function.Injective A)
    (hm : ∀ i j s d s' d', A i = .move s d → A j = .move s' d' →
      (s = s' ∨ d = d') → i = j) : Tiled R L A := by
  refine ⟨hv,?_⟩
  intro i j hn u v he
  rcases Placed.collision (hv i) (hv j) he with h|⟨s,d,s',d',hi,hj,h⟩
  · exact hn (ha h)
  exact hn (hm _ _ _ _ _ _ hi hj h)

end AH.Wick.Clock
