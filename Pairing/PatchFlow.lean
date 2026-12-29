module

public import Pairing.RideCertified

/-! # Identifying a regular fixed move by the two signed strip sums -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}
local notation "🅒" => (CrossFree δ T V)
local notation "🅔" => (openHop δ T P)

def flowAt (V : Finset (Block X I n)) (s : Strip X I (side n)) :=
  ∑ z ∈ V, Pulse.incidence s z

local notation "🅐" => (flowAt V)

omit [AddCommGroup X] in
theorem flowAt.upper (hp : 0 < 🅐 s) : ∃ z ∈ V, ∃ d, z = .move s d := by
  by_contra hn
  apply hp.not_ge
  unfold flowAt
  apply sum_nonpos
  intro z hz
  cases z with
  | quiet => exact le_rfl
  | move a b =>
    have he : s ≠ a := by rintro rfl; exact hn ⟨_,hz,b,rfl⟩
    change Pulse.unit s a - Pulse.unit s b ≤ 0
    rw [sub_nonpos]
    simp only [Pulse.unit,ite_eq_right he]
    split <;> simp

omit [AddCommGroup X] in
theorem flowAt.lower (hp : 🅐 d < 0) : ∃ z ∈ V, ∃ s, z = .move s d := by
  by_contra hn
  apply hp.not_ge
  unfold flowAt
  apply sum_nonneg
  intro z hz
  cases z with
  | quiet => exact le_rfl
  | move a b =>
    have he : d ≠ b := by rintro rfl; exact hn ⟨_,hz,a,rfl⟩
    change 0 ≤ Pulse.unit d a - Pulse.unit d b
    rw [sub_nonneg]
    simp only [Pulse.unit,ite_eq_right he]
    split <;> simp

set_option maxHeartbeats 450000 in
theorem CrossFree.recognize (hc : 🅒) (ho : 🅔) (ha : 0 < 🅐 P.upper)
    (hb : 🅐 P.lower < 0) : P ∈ V := by
  obtain ⟨a,b,rfl,_,hn⟩ := ho
  change 0 < 🅐 a at ha
  change 🅐 b < 0 at hb
  obtain ⟨z,hz,d,rfl⟩ := flowAt.upper ha
  obtain ⟨z',hz',s,rfl⟩ := flowAt.lower hb
  have he : (Placed.move a d) = (Placed.move s b) := by
    by_contra h
    have hv := hc (Placed.move a d) hz (Placed.move s b) hz' h
    exact hn hv
  have hh : d = b := (Placed.move.inj he).2
  subst d
  exact hz

end AH.Census.Group.Heat.Motion.Passage
