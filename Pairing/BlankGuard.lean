module

public import Pairing.ShieldScale
public import Pairing.BlankFixed
public import Pairing.BlankFields
public import Pairing.BlankDial

/-! # Unlabelled clock for both the guard and a tested route -/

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

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "a₀" => M.a i l

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter

local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable (hc : sameClock T T')
include hc

omit [Fintype J] [Fintype J'] [Fintype ι] [Fintype Y] [Nonempty J] [Nonempty J'] [Fintype B] [Fintype C] in
theorem idle_transport (hs : blankEnds I T τ₁ τ₂) : blankEnds I T' τ₁ τ₂ := by
  have h (u : Stamp (side n) (Sweep.width X I)) (hu : finePins I T u = none) :
      finePins I T' u = none := by
    cases he : finePins I T' u with
    | none => rfl
    | some a =>
      obtain ⟨x,q⟩ := a
      obtain ⟨p,hp⟩ := (hc.pin I u x).mpr ⟨q,he⟩
      rw [atPin,hu] at hp
      contradiction
  exact ⟨h _ hs.1,h _ hs.2⟩

omit [Fintype J] [Fintype J'] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] [Fintype ι] [Fintype Y] in
theorem Yard.transport (a : 𝙏) :
    Yard M T' S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇ :=
  ⟨a.dim,a.nn,a.one,a.chem_eq,a.strong,a.root,a.scale_eq,a.lower,a.upper,a.stages,a.step,
    a.fine,by rw [← occupied_clock hc]; exact a.rare,a.dates,idle_transport hc a.idle,
    a.pinch,a.clock,a.depth,a.pos,a.room,
    fun s hs i hi => a.time s hs i (by rw [hc.same_track]; exact hi),
    a.band,a.duration_le,a.area,a.visits,a.surface_cost⟩

omit [Fintype J] [Nonempty J] in
theorem SideTest.blank (h : SideTest δ T S₁ A τ stock₀ L t U β η a x z) (hr : Ribbon S₁ A L) :
    SideTest δ (blankRecord T') S₁ A τ stock₀ L t U β η
      (scanDial a.e S₁ (blankRecord T') t β a.h) x z := by
  rw [← blank_eq hc]
  obtain ⟨Ω,F,c,K,hp,hs⟩ := h.reads
  exact ⟨rfl,h.can,h.contains,h.scales,Ω,F,c,0,hp.blank hr.fill.1,hs⟩

end Recorder
end Table

end Passage
end AH.Census.Group.Heat.Motion
