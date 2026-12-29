module

public import Pairing.PatchWindow

/-! # A regular move cannot cross a cleared temporal boundary -/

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
local notation "🅔" => (openHop δ T P)

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}
local notation "🅕" => (staticPool δ S A T L v S₀ E)
local notation "🅖" => (guardStock δ S A T L t U μ β)

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
local notation "🅜" => (windowStrip T 🅙 🅚)
local notation "🅝" => (Cool δ S A T L t U μ β)
local notation "🅞" => (Cleared δ S A T L)
local notation "🅟" => (Pulse.markTime P)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

theorem static_hop (hs : Simple δ) (hp : P ∈ 🅕) (hl : P.leg s) (hg : s ∈ 🅖) : 🅔 := by
  obtain ⟨h,h'⟩ := movePool.common (staticPool.sub hp)
  exact h.hop hs h' ((mem_filter.mp hg).2.2 _ (staticPool.sub hp) hl)

theorem static_misses (hp : P ∈ 🅕) (hl : P.leg s) (hg : s ∈ 🅖) (ho : 🅔)
    (hc : 🅞 w s.site) : ¬ holdsAt s (π₀ w,s.site) := by
  intro hh
  have h : 🅝 s := ⟨hg,w,hh,hc⟩
  have hz := h.separate (staticPool.sub hp) hl (.inl rfl)
  obtain ⟨s₁,s₂,rfl,_,hn⟩ := ho
  rcases hl with rfl|rfl
  · exact (links_both hn).1 (.inl hz)
  exact (links_both hn).2 (.inl hz)

theorem leg_time (hc : Common I T P) (hl : P.leg s) :
    holdsAt s (🅟,s.site) := by
  cases P with
  | quiet a p => change s = a at hl; subst s; exact hc.up
  | move s d =>
    rcases hl with rfl|rfl
    · exact hc.up
    exact hc.down

theorem static_interval (hs : Simple δ) (hp : P ∈ 🅕) (hl : P.leg s)
    (hg : s ∈ 🅖) (ha : 🅜 s) (h₁ : 🅞 a₁ s.site) (h₂ : 🅞 a₂ s.site) :
    🅜 P.upper ∧ 🅜 P.lower := by
  have ho := static_hop hs hp hl hg
  have hc := (movePool.common (staticPool.sub hp)).1
  obtain ⟨hx,hy⟩ := ha.between (leg_time hc hl) (static_misses hp hl hg ho h₁)
    (static_misses hp hl hg ho h₂)
  exact ⟨⟨hc.upper,_,hx,hy,hc.up⟩,⟨hc.lower,_,hx,hy,hc.down⟩⟩

end AH.Census.Group.Heat.Motion.Passage
