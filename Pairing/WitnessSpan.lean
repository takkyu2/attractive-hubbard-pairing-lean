module

public import Pairing.TrackBin

/-! # Moving intervals are tagged by a bin and the sign of their switch -/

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

omit [Fintype X] [Fintype I] in
theorem regularBin.coupled {R : Tape n J} (hr : regularBin e δ F c b R h)
    (hj : F j = c) (hk : F k = c)
    (hj' : Switch b R j false l r) (hk' : Switch b R k true l' r') :
    Window b R j k l r l' r' ∧ max l l' ∈ choices b R j k h ∧
    ∃ a, e j = src δ a ∧ e k = dst δ a := by
  rcases hr with hs|⟨i,a,u,v,hw,hp⟩
  · exact (holds hs hj ⟨_,_,_,hj'⟩).elim
  obtain ⟨h₁,h₂,_⟩ := hp.describe hw hj hj'
  obtain ⟨h₃,h₄,_⟩ := hp.describe hw hk hk'
  have ht : Window b R j k l r l' r' := ⟨hj'.interval,hk'.interval,by omega⟩
  refine ⟨ht,choice_iff.mpr ⟨_,_,_,_,ht,rfl,by omega⟩,a,?_,?_⟩
  · rcases hp.detect hw hj hj' with ⟨_,hf⟩|⟨hx,_⟩
    · contradiction
    exact hx
  rcases hp.detect hw hk hk' with ⟨hx,_⟩|⟨_,hf⟩
  · exact hx
  contradiction

def Tagged (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n)) (T : Record X (side n))
    (b : Bin n) (p : Bool) (s : Strip X I (side n)) :=
  ∃ (j : J) (l r : ℕ) (hb : Straight b) (hi : Switch b (projected e S T) j p l r),
    F j = c ∧ s = fineSpan I (e j) hb hi.ordered hi.right.1

variable {s s' : Strip X I (side n)} {p : Bool}

theorem Tagged.unique (hr : regularBin e δ F c b Φ h)
    (ha : Tagged e F c S T b p s) (hd : Tagged e F c S T b p s') :
    s = s' := by
  obtain ⟨j,l,r,hb,hj',hj,rfl⟩ := ha
  obtain ⟨k,l',r',hb',hk',hk,rfl⟩ := hd
  obtain ⟨rfl,rfl,rfl⟩ := hr.unambiguous hj hk hj' hk'
  rfl

theorem Tagged.changes (ha : Tagged e F c S T b p s) :
    ¬stays F c b Φ := by
  obtain ⟨j,l,r,_,h',hj,_⟩ := ha
  exact fun hg => holds hg hj ⟨_,_,_,h'⟩

theorem Tagged.started (ha : Tagged e F c S T b p s) :
    ∃ u, s.lo = pinSlot X I u ∧ Wire.zIndex n u ∈ b.indices := by
  obtain ⟨j,l,r,hb,h',_,rfl⟩ := ha
  refine ⟨b.stage l,rfl,?_⟩
  simpa [Bin.stage] using b.slot_mem h'.left.1

theorem Tagged.inside (ha : Tagged e F c S T b p s) (hs : b.indices ⊆ S)
    {v : Fin (side n)} (hv : v ∈ track T s) : Wire.zIndex n v ∈ b.indices := by
  obtain ⟨j,l,r,hb,h',_,rfl⟩ := ha
  exact h'.interval.admitted I hb hs hv

theorem Tagged.bin {i k : B} (hd : Layout S D)
    (ha : Tagged e F c S T (D i) p s) (hb : Tagged e F c S T (D k) p s) :
    i = k := by
  obtain ⟨u,hu,hi⟩ := ha.started
  obtain ⟨v,hv,hk⟩ := hb.started
  obtain rfl := (pins_strict X I).injective (hu.symm.trans hv)
  exact of_not_not fun he => disjoint_left.mp (hd.dis i k he) hi hk

end AH.Census.Group
