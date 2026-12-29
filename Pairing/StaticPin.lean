module

public import Pairing.ReadRider
public import Pairing.RideMute

/-! # Untouched background pins of an unmarked passenger -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {T T' : Record X (side n)} {b : Bin n} {S : Finset (Coord n)}
    {K L h i l r : ℕ} {p : Bool} {e : J ↪ X} {j k : J} {x y : X}
    {P : Block X I n}

open Heat.Motion Heat.Motion.Passage
variable [Fintype B] {A : B → Bin n} {w w' : Word B I} {z : Slots A w}
    {z' : Slots A w'} {u : Fin (side n)} {a₀ : B}

variable {ι : Type} {j₀ : ι} {Z : Finset ι}
    {F : Node X I (side n) → ℝ} {path : ι → Node X I (side n) → ℝ}

open Pulse
local notation "Ω₀" => (overlay F path Z)
local notation "Ω₁" => (paint I T Ω₀)

theorem Pulse.Clear.remaining (hc : Pulse.Clear I T F path Z)
    (hp : Ω₁ u = some (x,p)) (hx : F (pinSlot X I u,x) = 1) : p = true := by
  obtain ⟨q,hq⟩ := (paint_clock _ _).mpr ⟨p,hp⟩
  have ha := (fine_some I T).mpr ⟨u,rfl,hq⟩
  have hb := paint_pins hc.bits _ _ _ ((fine_some I Ω₁).mpr ⟨u,rfl,hp⟩)
  have h0 (i) (hi : i ∈ Z) : path i (pinSlot X I u,x) = 0 := by
    by_contra he
    exact (ne_zero_of_eq_one hx) (hc.free _ hi _ _ _ ha he)
  rw [overlay,sum_eq_zero h0,add_zero,hx] at hb
  exact field_bit_eq (q := true) hb

variable {D : B → Bin n} {v v₁ v₂ : Fin (side n)} {y : X} {E : Finset X}

theorem mute.remains (hx : atPin (finePins I T) (pinSlot X I u) x true)
    (ho : labelledAt δ S D T L v (pinSlot X I u,x) y) (hy : y ∉ E) :
    mute δ S D T L v v₁ v₂ E (pinSlot X I u,x) = 1 := by
  rw [mute]
  split
  · rename_i hh
    obtain ⟨_,_,y',hy',ho'⟩ := hh
    exact (hy ((ho.unique ho').symm ▸ hy')).elim
  exact (Pulse.pinned_trace _ _ _ hx).symm

end AH.Census.Group
