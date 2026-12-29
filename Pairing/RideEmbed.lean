module

public import Pairing.RideMidpoint

/-! # Embedding the path through a confined mark into the common tableau -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝒜" => display e₉ I c₉ () S D T L
local notation "𝒢" => Scan e₉ δ c₉ () S D T K L h

variable [Fintype B] {P : Block X I n}
local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I
local notation "𝓘" => itinerary δ S D T L
local notation "𝒰" => (tableau_tiled (δ := δ) (S := S) (D := D) (T := T) (L := L))

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}
local notation "𝓡" => (Ribbon S D L)
local notation "𝓣" => (TraceTo 𝒜 (t₀ a₁) (t₀ a₂) Y)

variable {ι : Type} {m : ι → ℕ}
  {f : ∀ i, Fin (m i+2) → Deck (Parcel.home W) I (fun _ => ()) () S D T L}
  {j : ι} {j₀ : Deck (Parcel.home W) I (fun _ => ()) () S D T L}
local notation "𝒴" => 𝓣 j₀ (m j) (f j)
local notation "𝓟" => (Paths 𝒜 (t₀ a₁) m f)

theorem lift_marks (g : 𝒢) (hy : (∀ x ∈ Y, innerSite δ W x)) (ht : 𝒴) (hi : seedAt 𝒜 (t₀ u) x j₀)
    (a : Fin (m j+2)) (ha : seedAt 𝒜 (t₀ v) y (f j a)) :
    𝓘 u v x y := by
  let f' (b : Fin (m j+2)) : ℬ := ⟨𝒜 (f j b),W,K,h,g,(f j b).property,
    hy _ (ht.stays b).1,hy _ (ht.stays b).2⟩
  have hr : RideRow ℬ₁ f' := fun b => ht.row b
  obtain ⟨b,rfl⟩ := ht.contains
  exact ⟨f' b,f' a,hi,ha,sameRide.trans 𝒰 (.inr (hr.prefix b)) (.inl (hr.prefix a))⟩

theorem meet_mark (g : 𝒢) (r : 𝓡) (hp : 𝓟) (ht : 𝒴)
    (hm : MidClock ω D u) (hu : T u = none)
    (hl : a₁ < u) (hr : u ≤ a₂) :
    ∃ (a : Fin (m j+2)) (x : X), seedAt 𝒜 (t₀ u) x (f j a) ∧
      𝓣 (f j a) (m j) (f j) := by
  obtain ⟨a,ha,hb⟩ := hp.intervals j (t₀ u) (pins_strict X I hl)
    (((pins_strict X I).monotone hr).trans ht.ends.2.le)
  have hh : across 𝒜 (f j a) (t₀ u) := by
    refine ⟨ha.le,lt_of_le_of_ne hb ?_⟩
    intro he
    have hv := (Placed.live_pins (g.valid (f j a))).2
    rw [← he,fine_slot,hu] at hv
    contradiction
  exact ⟨a,_,⟨hh,hm.still g r hu _ (ht.live _) hh,rfl⟩,{ht with contains := ⟨a,rfl⟩}⟩

end AH.Census.Group
