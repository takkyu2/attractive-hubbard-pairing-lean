module

public import Pairing.RideAudited

/-! # Choosing physical sockets at prescribed occupied or vacant positions -/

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

variable [Fintype B] {P : Block X I n}
local notation "𝒩" => (lines δ 0 0 0 0 T)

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
local notation "𝝾" => (guardStock δ S D T L t U μ β)

local notation "𝞂" => (closeMarks S T L)

local notation "𝞆" => (Cleared δ S D T L)
local notation "𝞇" => (Cool δ S D T L t U μ β)

local notation "𝞈" => (Audited δ W S D T K L h t U β η)
local notation "𝞉" => (deepSite δ W)
local notation "𝞊" => (covered 𝝾)

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}
local notation "𝞌" => (Set.range (position 𝒩 𝒜))

theorem Audited.covers (a : 𝞈) (hi : (τ,x) ∈ 𝞌) (hx : 𝞉 x) (he : 𝞂 x) :
    (τ,x) ∈ 𝞊 := by
  obtain ⟨s',⟨j,hj⟩,hh⟩ := (carried_iff 𝒜 𝒩 _).mp hi
  have hz : s'.site = x := (holds_iff.mp hh).1
  subst x
  exact ⟨s',a.stored j.property hj hx he,hh⟩

def IsPort (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (t U μ β : ℝ) (w : Node X I (side n)) :=
  ∃ s, Cool δ S D T L t U μ β s ∧ Pulse.shows I T s w

local notation "𝞏" => (IsPort δ S D T L t U μ β)

theorem Cleared.port (hc : 𝞆 v x) (hi : (t₀ v,x) ∈ 𝞊) : 𝞏 (t₀ v,x) := by
  obtain ⟨s',hs,hh⟩ := hi
  have hz : s'.site = x := (holds_iff.mp hh).1
  subst x
  exact ⟨s',⟨hs,v,hh,hc⟩,guardStock.gaps hs,hh⟩

omit [Fintype κ] [Fintype Ω] in
theorem IsPort.select (hp : AllPorts D₀ 𝞏) :
    ∃ C' : Socket κ Ω (Strip X I (side n)), Sockets I T C' D₀ ∧ AllPorts C' 𝞇 := by
  obtain ⟨he,hl,hg,hf⟩ := hp
  let f (w : Node X I (side n)) (hw : 𝞏 w) := Classical.choose hw
  let C' : Socket κ Ω (Strip X I (side n)) :=
    ⟨fun i => f _ (he i),fun i => f _ (hl i),fun b => f _ (hg b),fun b => f _ (hf b)⟩
  exact ⟨C',⟨fun i => (Classical.choose_spec (he i)).2,fun i => (Classical.choose_spec (hl i)).2,
    fun b => (Classical.choose_spec (hg b)).2,fun b => (Classical.choose_spec (hf b)).2⟩,
    fun i => (Classical.choose_spec (he i)).1,fun i => (Classical.choose_spec (hl i)).1,
    fun b => (Classical.choose_spec (hg b)).1,fun b => (Classical.choose_spec (hf b)).1⟩

end AH.Census.Group
