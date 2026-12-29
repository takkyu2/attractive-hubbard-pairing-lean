module

public import Pairing.PatchChart

/-! # Reassembling the time strips, two roads and residual balance from the charts -/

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
local notation "π₀" => pinSlot X I

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}
variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}

variable {U₀ : RawKey X n}
local notation "🔶" => (keyFlux I v₁ v₂ U₀)
local notation "🔷" => (traceBits I (Prod.snd (Prod.snd U₀)))
local notation "🔸" => (fixedMoves δ T 🅙 🅚 🔶 Zone)
local notation "🔺" => (A ∘ d₁)
local notation "🔻" => (A ∘ d₂)

local notation "𝔘" => (joinedBand S₁ S₂)
local notation "𝔞" => (FamilyScans δ S A T L v 𝔘 a₁ a₂ v₁ v₂ t U μ β 🔶 Zone)
local notation "𝔟" => (Road δ T 🔺 🔷 🔸 Zone)
local notation "𝔠" => (Road δ T 🔻 🔷 🔸 Zone)
local notation "𝔡" => (Surroundings δ T 🔺 🔻 𝔟 𝔠 🔷 🔸)
local notation "𝔢" => (Exposed δ T 🔺 🔷 🔸 Zone)
local notation "𝔣" => (Exposed δ T 🔻 🔷 🔸 Zone)
local notation "𝔤" => (Set.range α,Set.range γ,T')
local notation "𝔦" => (fixedStock δ T 🅙 🅚 (keyFlux I v₁ v₂ 𝔤) Zone)
local notation "𝔧" => (fixedMoves δ T 🅙 🅚 (keyFlux I v₁ v₂ 𝔤) Zone)
local notation "𝔨" => (Strips T 🔺 🔻 S₁ S₂ L (π₀ v₁) (π₀ v) (π₀ v₂) α γ mid)
local notation "𝔩" => (terminals I α γ mid (π₀ v₁) (π₀ v) (π₀ v₂))
local notation "𝔪" => (AllPorts 𝔩 (fun u => Zone (Prod.snd u)))

structure ChartCover (δ : I → X) (S : Finset (Coord n)) (A : B → Bin n) (T : Record X (side n))
    (L : ℕ) (v a₁ a₂ v₁ v₂ : Fin (side n)) (t U μ β : ℝ) (U₀ : RawKey X n)
    (d₁ : B₁ → B) (d₂ : B₂ → B) (S₁ S₂ : Finset (Coord n)) (Zone : X → Prop) : Prop where
  simple : Simple δ
  clock : sameClock T U₀.2.2
  charts : ∀ x, border δ Zone x →
    Charted δ S A T L v (joinedBand S₁ S₂) a₁ a₂ v₁ v₂ t U μ β U₀ (A ∘ d₁) (A ∘ d₂) x
  cuts : ∀ w, w = v₁ ∨ w = v ∨ w = v₂ → a₁ < w ∧ w ≤ a₂
  ribbon : Ribbon S A L
  early : Ribbon S₁ (A ∘ d₁) L
  late : Ribbon S₂ (A ∘ d₂) L
  lo : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v)
  hi : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂)
  first_two : twoBins (A ∘ d₁)
  last_two : twoBins (A ∘ d₂)

local notation "𝔝" => (ChartCover δ S A T L v a₁ a₂ v₁ v₂ t U μ β U₀ d₁ d₂ S₁ S₂ Zone)

local notation "𝔥" => (ChartCover δ S A T L v a₁ a₂ v₁ v₂ t U μ β 𝔤 d₁ d₂ S₁ S₂ Zone)

theorem ChartCover.scans (h : 𝔝) : 𝔞 := Charted.scans h.simple h.charts

theorem ChartCover.roads (h : 𝔝) : 𝔡 ∧ 𝔢 ∧ 𝔣 :=
  Charted.roads (fun x hx => h.charts x ⟨x,hx,.inl rfl⟩) h.early h.late h.clock

theorem ChartCover.foundation [Fintype ι] [Fintype Y] (h : 𝔥) (hx : Injective α) (hy : Injective γ)
    (hz : 𝔪) : ∃ P, 𝔨 P ∧ Fixed δ T t U μ β 𝔦 𝔧 P L ∧ InitialLaw 𝔦 𝔧 P (traceBits I T') :=
  FamilyScans.foundation (φ := traceBits I T') h.scans hx hy hz h.cuts h.ribbon
    h.early h.late h.lo h.hi h.first_two h.last_two

end AH.Census.Group.Heat.Motion.Passage
