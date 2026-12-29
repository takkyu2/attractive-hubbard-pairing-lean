module

public import Pairing.Resides

/-! # Exact identification of a static physical segment at an active bin stage -/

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

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

variable {i : ℕ} (hb : Straight b) (hs : b.indices ⊆ S)
  (hi : Interval b (projected e S T) j l r)

include hs in
theorem Interval.at_time (I : Type) [Fintype I] (hm : l ≤ i) (hi' : i < r)
    (ht : tape T (b.slot i) = none) :
    b.stage i ∈ track T (fineSpan I (e j) hb hi.lt hi.bound) := by
  have hl : l ≠ i := by rintro rfl; exact (hi.marked_ends hs).1 ht
  have hf := hi'.trans hi.bound
  exact (hi.alive I hb hs).mpr ⟨ht,(hb.lt (hi.lt.trans hi.bound) hf).mpr
    (lt_of_le_of_ne hm hl),(hb.lt hf hi.bound).mpr hi'⟩

include hs in
theorem Interval.resides (I : Type) [Fintype I] (hf : frequent F c b Φ L) (hj : F j = c)
    (hu : ∀ i q, b.marks Φ j i q → q = p)
    (hv : (Wire.zIndex n).symm v ∈ track T (fineSpan I (e j) hb hi.lt hi.bound)) :
    Resides e F c S T L j p v (fineSpan I (e j) hb hi.lt hi.bound) := by
  obtain ⟨z,hz⟩ := hi.left
  obtain ⟨w,hw⟩ := hi.right
  obtain rfl := hu _ _ hz
  obtain rfl := hu _ _ hw
  have hh := hi.area I hb hs hf hj
  exact ⟨recorded I hb hs hi hz hw,⟨⟨_,hj,rfl⟩,fun _ hv => hs (hi.admitted I hb hs hv),
    by omega⟩,rfl,hv⟩

include hs in
theorem Interval.identify (hm : l ≤ i) (hi' : i < r)
    (ha : Resides e F c S T L j p (b.slot i) a) :
    a = fineSpan I (e j) hb hi.lt hi.bound ∧ b.marks Φ j l p ∧ b.marks Φ j r p := by
  obtain ⟨z,hz⟩ := hi.left
  obtain ⟨w,hw⟩ := hi.right
  let d := fineSpan I (e j) hb hi.lt hi.bound
  have hd : d.BoundedBy Φ₀ z w := recorded I hb hs hi hz hw
  have hh := hi.at_time hb hs I hm hi' ha.free
  obtain ⟨_,hl,hr⟩ := (Panel.active ha.pinned (.inr (e j))).mp ha.time
  obtain ⟨_,hl',hr'⟩ := (Panel.active hd (.inr (e j))).mp hh
  obtain ⟨u,hu⟩ := (a.pos_iff _).mpr ⟨hl,hr.le⟩
  obtain ⟨u',hu'⟩ := (d.pos_iff _).mpr ⟨hl',hr'.le⟩
  have he : a.pos u = d.pos u' := Prod.ext (hu.trans hu'.symm) ha.site
  obtain ⟨he',rfl,rfl⟩ := ha.pinned.collision hd he
  exact ⟨he',hz,hw⟩

include hs in
theorem Window.common (I : Type) [Fintype I] (hw : Window b Φ j k l r l' r') :
    let s := fineSpan I (e j) hb hw.a.lt hw.a.bound
    let d := fineSpan I (e k) hb hw.d.lt hw.d.bound
    ∀ v : Coord n, v ∈ Group.active T (stages b Φ j k (max l l')) ↔
      (Wire.zIndex n).symm v ∈ track T s ∩ track T d := by
  intro s d v
  obtain ⟨u,rfl⟩ := (Wire.zIndex n).surjective v
  rw [Equiv.symm_apply_apply,hw.active_iff hb hs,mem_inter]
  unfold s d
  rw [hw.a.alive I hb hs,hw.d.alive I hb hs]
  tauto

include hs in
theorem Window.common_card (I : Type) [Fintype I] (hw : Window b Φ j k l r l' r') :
    let s := fineSpan I (e j) hb hw.a.lt hw.a.bound
    let d := fineSpan I (e k) hb hw.d.lt hw.d.bound
    (track T s ∩ track T d).card = (Group.active T (stages b Φ j k (max l l'))).card := by
  intro s d
  have he : Group.active T (stages b Φ j k (max l l')) =
      (track T s ∩ track T d).image (Wire.zIndex n) := by
    ext v
    rw [hw.common hb hs I v,mem_image]
    constructor
    · exact fun hv => ⟨_,hv,Equiv.apply_symm_apply _ _⟩
    rintro ⟨u,hu,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hu
  rw [he,card_image_of_injective _ (Wire.zIndex n).injective]

end AH.Census.Group
