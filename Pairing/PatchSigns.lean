module

public import Pairing.PatchFlow

/-! # Each surviving move has opposite unit flux at its two legs -/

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
local notation "🅐" => (flowAt V)
local notation "🅔" => (openHop δ T P)

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}
local notation "🅕" => (staticPool δ S A T L v S₀ E)
local notation "🅘" => (flowAt 🅕)

omit [AddCommGroup X] in
theorem flowAt.single (hp : P ∈ V) (_hs : P.leg s)
    (hu : ∀ Q ∈ V, Q.leg s → Q = P) : 🅐 s = Pulse.incidence s P := by
  unfold flowAt
  refine sum_eq_single_of_mem _ hp ?_
  exact fun z hz hn => untouched fun hl => hn (hu z hz hl)

theorem static_signs (hp : P ∈ 🅕) (ho : 🅔) :
    0 < 🅘 P.upper ∧ 🅘 P.lower < 0 := by
  have hh {s} (hs : P.leg s) : 🅘 s = Pulse.incidence s P :=
    flowAt.single hp hs (fun _ hq hl => watched.unique_leg (staticPool.mem.mp hq).1
      (staticPool.mem.mp hp).1 hl hs)
  rw [hh P.leg_upper,hh P.leg_lower]
  obtain ⟨a,b,rfl,hn,_⟩ := ho
  simp [Placed.upper,Placed.lower,Pulse.incidence,Pulse.unit,hn,Ne.symm hn]

theorem static_cross : CrossFree δ T 🅕 :=
  fun _ hp _ hq => movePool.cross _ (staticPool.sub hp) _ (staticPool.sub hq)

end AH.Census.Group.Heat.Motion.Passage
