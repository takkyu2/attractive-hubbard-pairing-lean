module

public import Pairing.RideStock
public import Pairing.GuardOuter

/-! # Controlling gaps at and across seams using marks on the undivided time interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}

local notation "𝞃" => (fun z : Fin (side n) => Wire.zIndex n z ∈ S)

def closeMarks (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (x : X) :=
  ∀ u w : Fin (side n), Wire.zIndex n u ∈ S → Wire.zIndex n w ∈ S → u.val+2*L ≤ w.val →
    ∃ i p, u ≤ i ∧ i < w ∧ T i = some (x,p)

local notation "𝞂" => (closeMarks S T L)

omit [Fintype B] in
theorem closeMarks.span (he : 𝞂 s.site) (hu : uncolored I T s) (ha : 𝞃 u) (hb : 𝞃 w)
    (h₁ : s.lo < t₀ u) (h₂ : t₀ w ≤ s.hi) : w.val < u.val+2*L := by
  by_contra! hn
  obtain ⟨i,p',hi,hi',hp⟩ := he u w ha hb hn
  obtain ⟨_,_,hr⟩ := hu
  exact hr.middle _ (h₁.trans_le ((pins_strict X I).monotone hi))
    ((pins_strict X I hi').trans_le h₂) p' ((fine_some I T).mpr ⟨i,rfl,hp⟩)

omit [Fintype B] in
theorem closeMarks.small (he : 𝞂 s.site) (hu : uncolored I T s) (ha : ∀ i ∈ track T s, 𝞃 i) :
    (track T s).card ≤ 2*L := by
  rcases (track T s).eq_empty_or_nonempty with hh|hh
  · simp [hh]
  let j := (track T s).min' hh
  have hj : j ∈ track T s := min'_mem _ _
  have hc : (track T s).image Fin.val ⊆ Ico j.val (j.val+2*L) := by
    intro i hi
    obtain ⟨a,h,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨(min'_le _ _ h : j ≤ a),he.span hu (ha _ hj) (ha _ h)
      (track_inside hu hj).1 (track_inside hu h).2.le⟩
  have hd := card_le_card hc
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hd
  omega

end AH.Census.Group
