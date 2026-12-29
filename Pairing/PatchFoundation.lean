module

public import Pairing.PatchSelect

/-! # The common reconstructed inventory meets all three fixed-background requirements -/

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
local notation "🅱" => (fixedStock δ T 🅙 🅚 ψ Zone)
local notation "🅴" => (fun w => w = v₁ ∨ w = v ∨ w = v₂)

variable (a : FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ Zone)

local notation "🅽" => (terminals I α γ mid (π₀ v₁) (π₀ v) (π₀ v₂))
local notation "🔈" => (fun w => a₁ < w ∧ w ≤ a₂)

variable {O R : Set X} {φ' : Node X I (side n) → ℝ}
local notation "🆃" => (remainingFlux φ (Set.range α) (Set.range γ) v₁ v₂)
local notation "🆄" => (FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β 🆃 Zone)
local notation "🆅" => (fixedStock δ T 🅙 🅚 🆃 Zone)
local notation "🆆" => (fixedMoves δ T 🅙 🅚 🆃 Zone)

variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}
local notation "🆇" => (fun u => Zone (Prod.snd u))
local notation "🆈" => (Strips T (A ∘ d₁) (A ∘ d₂) S₁ S₂ L (π₀ v₁) (π₀ v) (π₀ v₂) α γ mid)
local notation "🆉" => (AllPorts 🅽 🆇)

namespace FamilyScans
include a

theorem select (h : 🆉) (hv : ∀ w, 🅴 w → 🔈 w) :
    ∃ P, Sockets I T P 🅽 ∧ AllPorts P (fun s => s ∈ 🅱 ∧ ∃ w, 🅴 w ∧ holdsAt s (π₀ w, Span.site s)) := by
  have he i := a.port (x := α i) (h.1 i) (.inl rfl) (hv v₁ (.inl rfl))
  have hl j := a.port (x := γ j) (h.2.1 j) (.inr (.inr rfl)) (hv v₂ (.inr (.inr rfl)))
  have hm b := a.port (x := mid b) (h.2.2.2 b) (.inr (.inl rfl)) (hv v (.inr (.inl rfl)))
  choose P hP hp using he
  choose Q hQ hq using hl
  choose R hR hr using hm
  exact ⟨⟨P,Q,fun b => R (!b),R⟩,⟨hP,hQ,fun b => hR (!b),hR⟩,hp,hq,fun b => hr (!b),hr⟩

omit a in
theorem foundation [Fintype ι] [Fintype Y] (h : 🆄) (hx : Injective α) (hy : Injective γ)
    (hz : 🆉) (hv : ∀ w, 🅴 w → 🔈 w)
    (r : Ribbon S A L) (r₁ : Ribbon S₁ (A ∘ d₁) L) (r₂ : Ribbon S₂ (A ∘ d₂) L)
    (e₁ : Within X I S₁ (π₀ v₁) (π₀ v)) (e₂ : Within X I S₂ (π₀ v) (π₀ v₂))
    (b₁ : twoBins (A ∘ d₁)) (b₂ : twoBins (A ∘ d₂)) :
    ∃ P, 🆈 P ∧ Fixed δ T t U μ β 🆅 🆆 P L ∧ InitialLaw 🆅 🆆 P φ := by
  obtain ⟨P,hp,hg⟩ := h.select hz hv
  refine ⟨P,⟨r₁,r₂,e₁,e₂,b₁,b₂,?_,hp,hx,hy⟩,h.fixed hg,h.initial hx hy hp⟩
  intro x ha
  have h₀ := hv v₁ (.inl rfl)
  have ho : Observed T A x := by
    apply h.observed r (h₀.1.trans_le h₀.2)
    rcases ha with ⟨i,rfl⟩|⟨j,rfl⟩|⟨b,rfl⟩
    · exact hz.1 i
    · exact hz.2.1 j
    exact hz.2.2.2 b
  exact ⟨fun j => ho (d₁ j),fun j => ho (d₂ j)⟩

end FamilyScans

end AH.Census.Group.Heat.Motion.Passage
