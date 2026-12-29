module

public import Pairing.WipeViewing
public import Pairing.MenuScan
public import Pairing.CorridorSide
public import Pairing.SelectZone

/-! # A calibrated scan of one endpoint verifies every accepted short word -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}

open Table.Recorder Pulse
variable [Fintype J] [Fintype ι] {K₇ L₇ R₇ r₇ h₇ : ℕ} {t U β ν E : ℝ}
  {π : X → Ω} {ρ : Ω → Ω → ℕ} {home : ι → Ω} {S₇ S₈ : Finset (Coord n)}
  {w₇ : Word B I} {z : X} {j₇ : J ↪ X} {G₇ : Finset (Strip X I (side n))}
  {φ : Node X I (side n) → ℝ}
local notation "𝖆" => (Viewing j₇ δ T φ S₇ A π ρ home r₇ N K₇ L₇ R₇ t U β ν η E)
local notation "𝖇" => (reachSize σ D H)
local notation "𝖉" => (scanDial j₇ S₇ T t β h₇)
local notation "𝖊" => (accepts A δ u F 𝖉 m σ D H η x w₇)
local notation "𝖋" => (SideTest δ T S₇ A F G₇ L₇ t U β η 𝖉 x w₇)

def SiteLens (g : Spectral.Grid δ L) (A : B → Bin n) (u : B → ℝ) (S : Finset (Coord n))
    (T : Record X (side n)) (φ : Node X I (side n) → ℝ)
    (π : X → Ω) (ρ : Ω → Ω → ℕ) (home : ι → Ω) (r N K L₀ R h : ℕ)
    (t U β ν η E : ℝ) (m : ℕ) (σ D H : ℝ) (z : X) (e : J ↪ X) :=
  ∃ (Y : Type) (F : J → Y) (c : Y),
    Prepared e δ F c S A T 0 L₀ h t U β η ∧
    (∀ y, inBox g (reachSize σ D H) (y-z) → face e F c y) ∧
    ∀ x w, inBox g (D*σ) (x-z) → soloWord I A u m σ D H w →
      Viewing e δ T φ S A π ρ home r N K L₀ R t U β ν η E x w

local notation "𝖈" => (SiteLens g A u S₇ T φ π ρ home r₇ N K₇ L₇ R₇ h₇ t U β ν η E m σ D H z j₇)

omit [Nonempty J] in
theorem SiteLens.full (h : 𝖈) (hy : inBox g 𝖇 (y-z)) : y ∈ Set.range j₇ := by
  obtain ⟨_,_,_,_,hh,_⟩ := h
  obtain ⟨j,hj,_⟩ := hh _ hy
  exact ⟨j,hj⟩

theorem SiteLens.tests (h : 𝖈) (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L₇ h₇)
    (hu : ∀ b, 0 ≤ u b) (hΘ : 0 < ∑ b, u b) (hx : inBox g (D*σ) (x-z)) (hw : 𝖊)
    (hG : ∀ y, inBox g 𝖇 (y-z) → encloses G₇ S₇ y) : 𝖋 ∧ 𝖆 x w₇ := by
  obtain ⟨_,_,_,hp,hf,hv⟩ := h
  exact ⟨accepted_side g hp hg hu hΘ hx hw hf hG,hv _ _ hx hw.1⟩

end Passage
end AH.Census.Group.Heat.Motion
