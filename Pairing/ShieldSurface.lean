module

public import Pairing.ShieldBuffer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The observation perimeter stays within one extra coarse lattice unit -/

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
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}
local notation "𝙰" => Pulse.array T' G V u₇ v₇
local notation "𝙱" => lines δ t U μ β T'
local notation "𝙲" => origin 𝙱 𝙰
local notation "𝙳" => position 𝙱 𝙰
local notation "𝙴" => spacetime δ t U μ β i₀ T'
local notation "𝙵" => Beacon.perimeter m k₀ 𝙴 𝙲 𝙳
local notation "𝙸" => labels Y₅ π ρ o (r₂+1)

omit [Fintype I] [Fintype X] in
theorem gate_near (hm : Veil.Measure ρ) (hs : (∀ x y, nextTo δ x y → ρ (π x) (π y) ≤ 1)) (l : Index X I) :
    ρ (π (Sweep.tail δ l)) (π (Sweep.head δ l)) ≤ 1 := by
  cases l with
  | inl e => exact hs _ _ ⟨e,rfl,rfl⟩
  | inr x => exact (hm.self _).le.trans (Nat.zero_le _)

theorem surface (hm : Veil.Measure ρ) (hs : (∀ x y, nextTo δ x y → ρ (π x) (π y) ≤ 1))
    (hg : Assembly T' G V u₇ v₇) (hc : sameClock T T')
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (ha : (∀ s ∈ G, ρ o (π (Span.site s)) ≤ r₂)) (hu : (∀ s ∈ G, ∀ i ∈ Sweep.Panel.track T s, Wire.zIndex n i ∈ Q₇)) (hl : (∀ i, Wire.zIndex n i ∈ Q₇ → Beacon.bandOf m k₀ (pinSlot X I i) ∈ Y₅)) : 𝙵 ⊆ 𝙸 := by
  have hp (i : Fin (side n)) (l : Index X I) (a : Part T' G V κ) (x y : X)
      (h : (i,x) ∈ foot I T' (𝙰 a)) (hd : ρ (π x) (π y) ≤ 1) :
      𝙖 (gateSlot i l,y) ∈ 𝙸 := by
    obtain ⟨s,hs,hi,rfl⟩ := (foot_leg _ _ _).mp h
    have he := (hg.legs s).mp ⟨a,hs⟩
    refine mem_product.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,(hm.tri _ _ _).trans
      (Nat.add_le_add (ha s he) hd)⟩⟩
    rw [← hc.same_track] at hi
    have hb := hl i (hu s he i hi)
    change Beacon.bandOf m k₀ (gateSlot i l) ∈ Y₅
    simpa only [gateSlot,pinSlot,Beacon.bandOf,Beacon.stage_clock] using hb
  have hh := hg.tiled (M := 𝙱)
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  rcases (mem_filter.mp hv).2 with hh'|hh'
  · obtain ⟨_,i,l,a,_,rfl,hq⟩ := left_gate hh ht hβ hμ hh'
    exact hp i l a _ _ hq ((hm.symm _ _).le.trans (gate_near hm hs l))
  obtain ⟨_,i,l,a,_,rfl,hq⟩ := right_gate hh ht hβ hμ hh'
  exact hp i l a _ _ hq (gate_near hm hs l)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
