module

public import Pairing.PanelTrack
public import Pairing.PanelScale

/-! # Duration and support of whole pin intervals -/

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

theorem Interval.short {R : Tape n J} (hi : Interval b R j l r)
    (hf : frequent F c b R L) (hj : F j = c) :
    r - l ≤ 2*L := by
  by_contra! he
  have := hi.bound
  obtain ⟨a,p,h₁,h₂,h₃⟩ := hf j hj (l+1) (by omega)
  have := hi.empty a ⟨p,h₃⟩
  omega

variable (I) (hb : Straight b) (hs : b.indices ⊆ S)
  (hi : Interval b (projected e S T) j l r)

include hs in
theorem Interval.alive {v : Fin (side n)} :
    v ∈ track T (fineSpan I (e j) hb hi.lt hi.bound) ↔
      T v = none ∧ b.stage l < v ∧ v < b.stage r := by
  obtain ⟨p,hp⟩ := hi.left
  obtain ⟨q,hq⟩ := hi.right
  rw [Panel.active (recorded I hb hs hi hp hq) (.inr (e j))]
  by_cases hu : T v = none
  · have hn : v ≠ b.stage l := by rintro rfl; exact (hi.marked_ends hs).1 hu
    exact and_congr Iff.rfl (Sweep.slot_mem (I := I) (X := X) (k := ((order X I).symm (.inr (e j))).castSucc) hn)
  simp [hu]

include hs in
theorem Interval.admitted {v : Fin (side n)} (hv : v ∈ track T (fineSpan I (e j) hb hi.lt hi.bound)) :
    Wire.zIndex n v ∈ b.indices := by
  obtain ⟨_,h₁,h₂⟩ := (hi.alive I hb hs).mp hv
  obtain ⟨i,h₃,h₄,rfl⟩ := hb.middle hi.bound hi.lt h₁ h₂
  simpa only [Bin.stage,Equiv.apply_symm_apply] using b.slot_mem (h₄.trans hi.bound)

include hs in
theorem Interval.area (hf : frequent F c b Φ L) (hj : F j = c) :
    (track T (fineSpan I (e j) hb hi.lt hi.bound)).card ≤ 2*L := by
  have he : track T (fineSpan I (e j) hb hi.lt hi.bound) ⊆
      (Ico l r).image b.stage := by
    intro v hv
    obtain ⟨_,h₁,h₂⟩ := (hi.alive I hb hs).mp hv
    obtain ⟨i,h₃,h₄,rfl⟩ := hb.middle hi.bound hi.lt h₁ h₂
    exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨h₃.le,h₄⟩,rfl⟩
  apply (card_le_card he).trans
  apply card_image_le.trans
  rw [Nat.card_Ico]
  exact hi.short hf hj

end AH.Census.Group
