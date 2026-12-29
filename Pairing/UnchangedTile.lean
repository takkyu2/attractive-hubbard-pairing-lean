module

public import Pairing.BracketPin
public import Pairing.PinEdit

/-! # A physical tile seeing no changed endpoint survives as the same tile -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
open Wick.Clock.ArrayCore

variable {T' : Record X (side n)} {χ : Node X I (side n) → ℝ} {m : ℕ}
  {s d : Strip X I (side n)}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "𝒜₂" => display e I F c S D T' L


omit [Fintype B] in
theorem Tagged.transfer (hs : (D i).indices ⊆ S) (g : sameClock T T')
    (hv : changesIn I T T' χ) (ha : Tagged e F c S T (D i) p s)
    (hl : χ s.left ≠ 0) (hr : χ s.right ≠ 0) : Tagged e F c S T' (D i) p s := by
  obtain ⟨z,l,r,hb,hh,hz,rfl⟩ := ha
  have hp := (projected_mark hs hh.left.1).mp hh.left
  have hq := (projected_mark hs hh.right.1).mp hh.right
  have ht : Switch (D i) (projected e S T') z p l r := by
    refine ⟨(projected_mark hs hh.left.1).mpr (of_not_not fun hn => hl (hv _ _ _ hp hn)),
      (projected_mark hs hh.right.1).mpr (of_not_not fun hn => hr (hv _ _ _ hq hn)),hh.ordered,?_⟩
    intro u b hu
    obtain ⟨q,hq'⟩ := (g _ _).mpr ⟨b,(projected_mark hs hu.1).mp hu⟩
    exact hh.gap u q ((projected_mark hs hu.1).mpr hq')
  exact ⟨z,l,r,hb,ht,hz,rfl⟩

omit [Fintype B] [AddCommGroup X] in
theorem allowed.transfer (ha : allowed e F c S T L s) (g : sameClock T T') :
    allowed e F c S T' L s := by
  unfold allowed
  rw [← g.same_track]
  exact ha

variable {x : Node X I (side n)}
  (g : sameClock T T') (hv : changesIn I T T' χ)
  (hp : deep δ T' (origin (lines δ t U μ β T') (display e I F c S D T' L)) (position (lines δ t U μ β T') (display e I F c S D T' L)) L m χ)
  (hx : x ∉ Set.range (position (lines δ t U μ β T') (display e I F c S D T' L)))

omit [Fintype B] in
include g hp hx in
theorem preserved_ends (hc : ∀ u, onSpan s u → close δ T L x u) :
    χ s.left ≠ 0 ∧ χ s.right ≠ 0 := by
  have he (u) (hu : onSpan s u) : χ u ≠ 0 := by
    apply hp.excludes (.inr hx)
    have hh := hc u hu
    unfold close at hh ⊢
    rw [← g.same_age I]
    exact hh
  exact ⟨he _ ⟨rfl,le_rfl,s.lt.le⟩,he _ ⟨rfl,s.lt.le,le_rfl⟩⟩

omit [Fintype B] in
include g hv hp hx in
theorem preserved_quiet (ha : availableBlock e F c S D T L (.quiet s p)) (hu : onSpan s x) :
    availableBlock e F c S D T' L (.quiet s p) := by
  obtain ⟨hl,hr⟩ := preserved_ends g hp hx (s := s)
    (fun _ hh => near_quiet ha.1 ha.2.2.2 hu hh)
  exact ⟨g.bounded ha.1 (hv.keep hl ha.1.first) (hv.keep hr ha.1.last),ha.2.transfer g⟩

omit [Fintype B] in
include g hv hp hx in
theorem preserved_move (hs : (D i).indices ⊆ S)
    (ha : Tagged e F c S T (D i) false s) (hb : Tagged e F c S T (D i) true d)
    (h₀ : (Placed.move s d).valid ℛ)
    {a : ℝ} (h₁ : Piece.regular a ((Placed.move s d).tile Λ))
    (h₂ : (foot I T (.move s d)).card ≤ 4*L)
    (hu : onSpan s x ∨ onSpan d x) :
    availableBlock e F c S D T' L (.move s d) := by
  rw [move_foot] at h₂
  have h₃ := (track_le T s false).le.trans ((card_le_card subset_union_left).trans h₂)
  have h₄ := (track_le T d true).le.trans ((card_le_card subset_union_right).trans h₂)
  have hs' (u) (hh : onSpan s u) : close δ T L x u := by
    rcases hu with hu|hu
    · exact near_quiet h₀.1 h₃ hu hh
    exact (near_cross h₀ h₁ h₃ h₄ hh hu).flip
  have hd' (u) (hh : onSpan d u) : close δ T L x u := by
    rcases hu with hu|hu
    · exact near_cross h₀ h₁ h₃ h₄ hu hh
    exact near_quiet h₀.2.1 h₄ hu hh
  obtain ⟨h₅,h₆⟩ := preserved_ends g hp hx hs'
  obtain ⟨h₇,h₈⟩ := preserved_ends g hp hx hd'
  exact ⟨i,ha.transfer hs g hv h₅ h₆,hb.transfer hs g hv h₇ h₈⟩

end AH.Census.Group
