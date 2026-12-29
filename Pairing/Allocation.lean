module

public import Pairing.TickDensity
public import Pairing.TickExchange

/-! # A static tile is charged to exactly one visible site -/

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

local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L

def booked (x : X) (p : Bool) (z : Block X I n) :=
  ∃ a, z = .quiet a p ∧ a.site = x

def schedule (T : Record X (side n)) : Block X I n → Finset (Coord n)
  | .quiet a _ => (track T a).image (Wire.zIndex n)
  | .move _ _ => ∅

def allocated (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (j : J) (p : Bool) :=
  univ.filter fun z : Deck e I F c S D T L => booked (e j) p z.val

omit [AddCommGroup X] in
theorem quiet_booked {x : X} : booked x p (Placed.quiet a q) ↔ q = p ∧ a.site = x := by
  simp [booked]

omit [AddCommGroup X] in
theorem quiet_schedule (T : Record X (side n)) :
    v ∈ schedule T (.quiet a p) ↔ (Wire.zIndex n).symm v ∈ track T a := by
  rw [schedule,mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [Equiv.symm_apply_apply]
  exact fun hv => ⟨_,hv,Equiv.apply_symm_apply _ _⟩

local notation "𝒵" => allocated e I F c S D T L

theorem allocated_iff {z : 𝒟} :
    z ∈ 𝒵 j p ∧ v ∈ schedule T z.val ↔
      ∃ a, z.val = .quiet a p ∧ Resides e F c S T L j p v a := by
  constructor
  · rintro ⟨hz,hv⟩
    obtain ⟨a,he,ha⟩ := (mem_filter.mp hz).2
    have hh := z.property
    rw [he] at hh hv
    exact ⟨a,he,hh.1,hh.2,ha,(quiet_schedule T).mp hv⟩
  rintro ⟨a,he,ha⟩
  rw [he]
  exact ⟨mem_filter.mpr ⟨mem_univ _,a,he,ha.site⟩,(quiet_schedule T).mpr ha.time⟩

theorem scheduled_unique {z w : 𝒟} (hz : z ∈ 𝒵 j p) (hw : w ∈ 𝒵 j p)
    (hv : v ∈ schedule T z.val) (hv' : v ∈ schedule T w.val) : z = w := by
  obtain ⟨a,he,ha⟩ := allocated_iff.mp ⟨hz,hv⟩
  obtain ⟨d,hf,hd⟩ := allocated_iff.mp ⟨hw,hv'⟩
  exact Subtype.ext (by rw [he,hf,(ha.unique hd).1])

def Resides.tile (D : B → Bin n) (ha : Resides e F c S T L j p v a) : Deck e I F c S D T L :=
  ⟨.quiet a p,ha.pinned,ha.ok⟩

theorem Resides.assigned (D : B → Bin n) (ha : Resides e F c S T L j p v a) :
    ha.tile D ∈ allocated e I F c S D T L j p ∧ v ∈ schedule T (ha.tile D).val :=
  allocated_iff.mpr ⟨_,rfl,ha⟩

theorem schedule_subset (z : 𝒟) : schedule T z.val ⊆ S := by
  obtain ⟨z,hz⟩ := z
  cases z with
  | move s d => exact empty_subset _
  | quiet a p =>
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact hz.2.2.1 _ hu

omit [AddCommGroup X] in
theorem common_size (T : Record X (side n)) (a d : Strip X I (side n)) (p q : Bool) :
    (schedule T (.quiet a p) ∩ schedule T (.quiet d q)).card = (track T a ∩ track T d).card := by
  rw [schedule,schedule,← image_inter _ _ (Wire.zIndex n).injective,
    card_image_of_injective _ (Wire.zIndex n).injective]

end AH.Census.Group
