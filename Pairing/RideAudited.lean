module

public import Pairing.RideCertified
public import Pairing.PulseReady
public import Pairing.RideReport

/-! # All moving tiles of a prepared physical scan are regular at the physical rate -/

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
local notation "𝒢" => Scan e₉ δ c₉ () S D T K L h

variable [Fintype B] {P : Block X I n}
local notation "ℳ" => watched δ S D T L
local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}
local notation "𝝲" => (Pulse.stock ℬ₁)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝼" => (lines δ t U μ β T)
local notation "𝝽" => (dilate t U)
local notation "𝝾" => (guardStock δ S D T L t U μ β)
local notation "𝞁" => (Piece.regular (𝝽^51))

local notation "𝞂" => (closeMarks S T L)

local notation "𝞉" => (deepSite δ W)

structure Audited (δ : I → X) (W : Finset X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (K L h : ℕ) (t U β η : ℝ) : Prop where
  scan : Scan (Parcel.home W) δ (fun _ => ()) () S D T K L h
  prepared : Prepared (Parcel.home W) δ (fun _ => ()) () S D T K L h t U β η
  scales : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h
  hop : 0 < t
  attr : 0 < U
  temp : 0 < β
  fine : 0 < η
  small : η ≤ 1/2
  large : 12/(dilate t U)^99 ≤ 1

local notation "𝞈" => (Audited δ W S D T K L h t U β η)

theorem Audited.ready (a : 𝞈) (hp : availableBlock e₉ c₉ () S D T L P) (hm : Pulse.moves P) : 𝞁 (P.tile 𝝼) := by
  obtain ⟨s',d',rfl⟩ := hm
  obtain ⟨i,hs,hd⟩ := hp
  obtain ⟨z,u,hz⟩ := fired_of_tags hs hd
  have hi := a.scan.layout.sub z.bin
  exact ((hz.pulse a.scan hi).regular (μ := μ) hi a.scan.simple (hz.edge a.scan)
    (a.scan.read.pins _) rfl a.hop a.attr a.temp a.scales a.prepared.loss
    a.fine a.small a.large).1

theorem Scan.witnessed (g : 𝒢) (hp : availableBlock e₉ c₉ () S D T L P) (hs : P.leg s) (hx : 𝞉 s.site) : ℳ P := by
  refine ⟨W,K,h,g,hp,?_⟩
  have hc := hx _ (.inl rfl)
  cases P with
  | quiet a p' =>
    change s = a at hs
    subst s
    exact ⟨hc,hc⟩
  | move a e =>
    obtain ⟨i,hl,hr⟩ := hp
    have h₁ := hl.near_home hr (g.read.moves _)
    rcases hs with rfl | rfl
    · exact ⟨hx _ (.inr h₁.1),hc⟩
    exact ⟨hc,hx _ (.inr h₁.2)⟩

theorem Audited.stored (a : 𝞈) (hp : availableBlock e₉ c₉ () S D T L P) (hs : P.leg s)
    (hx : 𝞉 s.site) (he : 𝞂 s.site) : s ∈ 𝝾 := by
  have hw := a.scan.witnessed hp hs hx
  have hm : s ∈ 𝝲 := mem_stock.mpr ⟨⟨P,hw⟩,hs⟩
  exact guardStock.has hw hs (he.small (movePool.assembly.colors hm)
    (fun _ hu => hw.inside hs hu)) (a.ready hp)

end AH.Census.Group
