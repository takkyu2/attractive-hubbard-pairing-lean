module

public import Pairing.SeamSpan

/-! # A consecutive fine pin interval inside the observation band -/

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


def spanAt (I : Type) [Fintype I] (x : X) (ho : v < w) : Strip X I (side n) :=
  ⟨x,pinSlot X I v,pinSlot X I w,pins_strict X I ho⟩

omit [Fintype B] in
theorem deserted.pin (ho : v < w) (hg : deserted T (e j) v w)
    (hv : T v = some (e j,p)) (hw : T w = some (e j,q)) :
    (spanAt I (e j) ho).BoundedBy ℛ p q := by
  refine ⟨(fine_some I T).mpr ⟨v,rfl,hv⟩,(fine_some I T).mpr ⟨w,rfl,hw⟩,?_⟩
  intro z hz hz' a ha
  obtain ⟨i,rfl,hi⟩ := (fine_some I T).mp ha
  exact hg i ((pins_strict X I).lt_iff_lt.mp hz) ((pins_strict X I).lt_iff_lt.mp hz') a hi

theorem Ribbon.available (a : Ribbon S D L) (hj : F j = c)
    (ho : v < w) (hg : deserted T (e j) v w)
    (hv : T v = some (e j,p)) (hw : T w = some (e j,q))
    (hv' : Wire.zIndex n v ∈ S) (hw' : Wire.zIndex n w ∈ S) (hd : w.val ≤ v.val+4*L) :
    allowed e F c S T L (spanAt I (e j) ho) := by
  have he {u : Fin (side n)} (hu : u ∈ track T (spanAt I (e j) ho)) : v < u ∧ u < w := by
    obtain ⟨hz,hr⟩ := (Panel.active (hg.pin ho hv hw) (.inr (e j))).mp hu
    have hn : u ≠ v := by rintro rfl; rw [hz] at hv; contradiction
    exact (slot_mem (X := X) (I := I) (v := w)
      (k := ((order X I).symm (.inr (e j))).castSucc) hn).mp hr
  refine ⟨⟨j,hj,rfl⟩,fun u hu => a.convex _ _ _ hv' hw' (he hu).1 (he hu).2,?_⟩
  have hs : (track T (spanAt I (e j) ho)).image Fin.val ⊆ Ico v.val w.val := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_Ico.mpr ⟨(he hu).1.le,(he hu).2⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hc
  omega

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Ribbon.one_bin (a : Ribbon S D L) (hl : l < (D i).len) (hr : r < (D i).len)
    (ho : (D i).stage l < (D i).stage r) (hg : deserted T (e j) ((D i).stage l) ((D i).stage r))
    (hv : T ((D i).stage l) = some (e j,p)) (hw : T ((D i).stage r) = some (e j,q)) :
    Interval (D i) Φ j l r := by
  have hs := a.fill.1.sub i
  have hb := a.straight i
  refine ⟨⟨_,(projected_mark hs hl).mpr hv⟩,⟨_,(projected_mark hs hr).mpr hw⟩,
    (hb.lt hl hr).mp ho,?_⟩
  rintro z ⟨u,hu⟩
  by_contra! he
  exact hg _ ((hb.lt hl hu.1).mpr he.1) ((hb.lt hu.1 hr).mpr he.2) u
    ((projected_mark hs hu.1).mp hu)

end AH.Census.Group
