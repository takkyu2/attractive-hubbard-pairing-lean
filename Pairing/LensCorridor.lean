module

public import Pairing.SiteLens
public import Pairing.CorridorClock

/-! # Re-use a site lens to build a corridor for any family reflecting the exposed traffic -/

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
local notation "𝖇" => (reachSize σ D H)
local notation "𝖈" => (SiteLens g A u S₇ T φ π ρ home r₇ N K₇ L₇ R₇ h₇ t U β ν η E m σ D H z j₇)
local notation "𝖉" => (scanDial j₇ S₇ T t β h₇)
variable {J₀ : Type} {y₀ : J₀ → X} {q₀ : J₀ → Word B I}

theorem lens_corridor (hl : 𝖈) (hd : Simple δ) (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U)
    (hη : 0 < η) (he : 12*η ≤ 1) (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L₇ h₇)
    (hτ : ∀ b, u b = duration (A b).indices (β*scale t U))
    (hu : ∀ b, 0 ≤ u b) (hΘ : 0 < ∑ b, u b)
    (hc : F.reflects δ (first A) (fun x => inBox g 𝖇 (x-z)) y₀ q₀) :
    Corridor g A u F 𝖉 m σ D H η z y₀ q₀ := by
  obtain ⟨_,_,_,hp,hf,_⟩ := hl
  exact prepared_corridor g hd hp ht hβ hU hη he hg hτ hu hΘ hf hc

end Passage
end AH.Census.Group.Heat.Motion
