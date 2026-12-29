module

public import Pairing.WitnessSpan
import Mathlib.Tactic.Positivity

/-! # A family of tiles available on a prepared record -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

abbrev Block (X I : Type) [Fintype X] [Fintype I] (n : ℕ) :=
  Placed (Depth (side n) (Sweep.width X I)) X

def allowed (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n))
    (T : Record X (side n)) (L : ℕ) (s : Strip X I (side n)) :=
  (∃ j, F j = c ∧ e j = s.site) ∧
  (∀ v ∈ track T s, Wire.zIndex n v ∈ S) ∧ (track T s).card ≤ 4*L

def availableBlock (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) :
    Block X I n → Prop
  | .quiet s p => s.BoundedBy (finePins I T) p p ∧ allowed e F c S T L s
  | .move s d => ∃ i, Tagged e F c S T (D i) false s ∧ Tagged e F c S T (D i) true d

variable {s d : Strip X I (side n)} {p : Bool}

theorem Tagged.pinned (ha : Tagged e F c S T b p s) (hs : b.indices ⊆ S) :
    s.BoundedBy Φ₀ p (!p) := by
  obtain ⟨j,l,r,hb,h',_,rfl⟩ := ha
  exact recorded I hb hs h'.interval h'.left h'.right

theorem Tagged.small (ha : Tagged e F c S T b p s) (hs : b.indices ⊆ S)
    (hf : frequent F c b Φ L) :
    allowed e F c S T L s ∧ (track T s).card ≤ 2*L := by
  obtain ⟨j,l,r,hb,h',hj,rfl⟩ := ha
  have hh := h'.interval.area I hb hs hf hj
  exact ⟨⟨⟨_,hj,rfl⟩,fun _ hv => hs (h'.interval.admitted I hb hs hv),by omega⟩,hh⟩

theorem Tagged.valid (ha : Tagged e F c S T b false s) (hd : Tagged e F c S T b true d)
    (hs : b.indices ⊆ S) (hr : regularBin e δ F c b Φ h) (hg : Simple δ) :
    (Placed.move s d).valid Φ₀ := by
  refine ⟨ha.pinned hs,hd.pinned hs,?_⟩
  obtain ⟨j,l,r,hb,hj',hj,rfl⟩ := ha
  obtain ⟨k,l',r',hb',hk',hk,rfl⟩ := hd
  obtain ⟨_,_,a,h₁,h₂⟩ := hr.coupled hj hk hj' hk'
  left
  change e j ≠ e k
  rw [h₁,h₂]
  exact (Strong.arc_distinct hg _).symm

theorem Tagged.regular (ha : Tagged e F c S T b false s) (hd : Tagged e F c S T b true d)
    (hs : b.indices ⊆ S) (hr : regularBin e δ F c b Φ h) (hg : Simple δ)
    (hf : frequent F c b Φ L) (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U)
    (hw : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/dilate t U) (hη : 0 < η) (he : η ≤ 1/2)
    (hu : 12/(dilate t U)^99 ≤ 1) :
    Piece.regular ((dilate t U)^51) ((Placed.move s d).tile Λ) ∧
      ((Placed.move s d).tile Λ).volume ≤ 1 := by
  obtain ⟨j,l,r,hb,hj',hj,rfl⟩ := ha
  obtain ⟨k,l',r',hb',hk',hk,rfl⟩ := hd
  obtain ⟨hw',hi,a,h₁,h₂⟩ := hr.coupled hj hk hj' hk'
  let s := fineSpan I (e j) hb hj'.ordered hj'.right.1
  let d := fineSpan I (e k) hb hk'.ordered hk'.right.1
  let H := crossTable t U μ β T s d δ
  change ((∀ i j, 0 ≤ H i j) ∧ 0 < Wick.Clock.overlap H ∧ Wick.Clock.safeBack H ∧
    1 ≤ ((dilate t U)^51)^2 * Wick.Clock.overlap H) ∧ Wick.Clock.overlap H ≤ 1
  suffices hp : (∀ i j, 0 ≤ H i j) ∧ 0 < Wick.Clock.overlap H ∧ Wick.Clock.overlap H ≤ 1 ∧
      1 ≤ ((dilate t U)^51)^2 * Wick.Clock.overlap H from
    ⟨⟨hp.1,hp.2.1,Or.inl hp.2.2.1,hp.2.2.2⟩,hp.2.2.1⟩
  refine ⟨cross_nn t U μ β T hg (show s.site = _ from h₁) (show d.site = _ from h₂) ht hβ,?_⟩
  have heq : Wick.Clock.overlap H = liveAmplitude T b Φ j k t β (max l l') := hw'.physical_overlap hb hs hg h₁ h₂ t U μ β
  rw [heq]
  obtain ⟨hl',hu'⟩ := size_bounds ht hβ (dilate_spec ht hU) hw hl hη he hf hj hi
  exact ⟨pos_of_mul_pos_right (zero_lt_one.trans_le hl') (sq_nonneg _),hu'.trans hu,hl'⟩

end AH.Census.Group
