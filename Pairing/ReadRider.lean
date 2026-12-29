module

public import Pairing.ReadSteps
public import Pairing.StreamOverlay

/-! # A path under the superposition of all selected rows -/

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

theorem Pulse.Clear.riding (hc : Pulse.Clear I T F path Z)
    (hj : j₀ ∈ Z) (hp : Ω₁ u = some (x,p))
    (hx : path j₀ (pinSlot X I u,x) = 1) : p = true := by
  obtain ⟨q,hq⟩ := (paint_clock _ _).mpr ⟨p,hp⟩
  have ha := (fine_some I T).mpr ⟨u,rfl,hq⟩
  have hb := paint_pins hc.bits _ _ _ ((fine_some I Ω₁).mpr ⟨u,rfl,hp⟩)
  have hn := ne_zero_of_eq_one hx
  rw [overlay,hc.free _ hj _ _ _ ha hn,zero_add,sum_eq_single_of_mem j₀ hj
    (fun j hj' he => hc.apart _ hj _ hj' he.symm _ _ _ ha hn),hx] at hb
  exact field_bit_eq (q := true) hb

theorem TimedWord.riding [Nonempty J] {a : Dial n X J} {t β : ℝ}
    {V : Finset (Block X I n)}
    (hc : copy a A δ T S t β x w z V) (hr : Ribbon S A L)
    (hv : ∀ q ∈ V, q.valid (finePins I Ω₁))
    (ha : Pulse.Clear I T F path Z) (hj : j₀ ∈ Z)
    (hl : ∀ u y, Wire.zIndex n u ∈ S → path j₀ (pinSlot X I u,y) =
      Wire.pin (Passage.location A δ x w z u) y) :
    TimedWord A δ Ω₁ x w z := by
  refine TimedWord.copied (hc.transport paint_clock) hr hv ?_
  intro u p hu hp
  exact ha.riding hj hp (by rw [hl _ _ hu]; simp [Wire.pin])

end AH.Census.Group
