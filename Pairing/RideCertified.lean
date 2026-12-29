module

public import Pairing.RideMeridian

/-! # The pooled fixed background with protected ports satisfies all fixed checks -/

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

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}
local notation "𝝪" => (univ.image ρ)
local notation "𝝫" => (mute δ S D T L v v₁ v₂ 𝝪)
local notation "𝝭" => (Inked δ S D T L v v₁ v₂)

variable {parts : κ → Finset (Block X I n)}
local notation "𝝮" => (movePool δ S D T L)
local notation "𝝯" => (Tally δ S D T L v S₀)
local notation "𝝰" => (staticPool δ S D T L v S₀ 𝝪)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}
local notation "𝝷" => (Fibre.line r (fun _ => none))
local notation "𝝸" => (rider D₀ 𝝷 parts)

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝾" => (guardStock δ S D T L t U μ β)
local notation "𝝿" => (staticPool δ S D T L v S₀ E)
local notation "𝞀" => (Pulse.trim 𝝾 𝝿)

local notation "𝞇" => (Cool δ S D T L t U μ β)

theorem Cool.above (hc : 𝞇 s) (hp : P ∈ 𝝮) : unlinkable δ T P.upper s :=
  or_iff_not_imp_left.mpr fun h h' => h (hc.separate hp P.leg_upper (flip_adjacent h')).symm

theorem Cool.below (hc : 𝞇 s) (hp : P ∈ 𝝮) : unlinkable δ T s P.lower :=
  or_iff_not_imp_left.mpr fun h h' => h (hc.separate hp P.leg_lower h')

theorem guardStock.mem_trim (hp : P ∈ 𝞀) : P ∈ 𝝮 := staticPool.sub (trim_mem.mp hp).1

omit [Fintype κ] [Fintype Ω] in
theorem guardStock.fixed (hc : AllPorts C₀ 𝞇) : Fixed δ T t U μ β 𝝾 𝝿 C₀ L := by
  obtain ⟨he,hl,hg,hf⟩ := hc
  exact ⟨fun _ hs => guardStock.gaps hs,fun _ hs => (mem_filter.mp hs).2.1,
    ⟨fun i => (he i).1,fun i => (hl i).1,fun i => (hg i).1,fun i => (hf i).1⟩,
    guardStock.keep,fun _ hp => movePool.common (mem_trim hp),guardStock.rates,
    fun _ hp _ hq => movePool.cross _ (mem_trim hp) _ (mem_trim hq),
    fun _ hp i => (he i).above (mem_trim hp),fun _ hp i => (hl i).below (mem_trim hp),
    fun _ hp b => ⟨(hf b).above (mem_trim hp),(hg b).below (mem_trim hp)⟩⟩

theorem guardStock.initial (ht : ∀ j, 𝝯 (ρ j) (parts j)) (hi : ∀ j, 𝝭 (ρ j) (𝝸 j))
    (hc : Sockets I T C₀ D₀) : InitialLaw 𝝾 𝝰 C₀ 𝝫 :=
  fun _ hs => Tally.balance ht hi hc _ (guardStock.sub hs)

end AH.Census.Group
