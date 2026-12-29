module

public import Pairing.CutLeg
public import Pairing.GuardRecord

/-! # Even the marked central insertion stays between the cut faces -/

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
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {s₀ : Strip X I (side n)}
local notation "𝔈" => (s₀.lo < τ₀ ∨ τ₂ ≤ s₀.hi)

theorem middle_limits {b' : Bool} (h : 𝐏)
    (hs : shows I T s₀ (τ₁,M.mid b')) :
    τ₀ ≤ s₀.lo ∧ s₀.hi < τ₂ := by
  obtain ⟨hl,hr⟩ := h.geom.reads _ (.inr (.inr ⟨b',rfl⟩))
  obtain ⟨a,_⟩ := h.geom.bins
  obtain ⟨a',_⟩ := h.geom.bins'
  obtain ⟨k,p,hk,hp⟩ := hl a
  obtain ⟨j,q,hj,hq⟩ := hr a'
  have hu := (h.geom.early.exacts _).mp (h.geom.front.sub (i := a) hk)
  have hv := (h.geom.late.exacts _).mp (h.geom.rear.sub (i := a') hj)
  obtain ⟨hx,h₁,h₂⟩ := holds_iff.mp hs.2
  change s₀.site = M.mid b' at hx
  rw [← hx] at hp hq
  obtain ⟨_,_,hh⟩ := hs.1
  exact ⟨hu.1.trans (le_of_not_gt fun hlt =>
    hh.middle _ hlt (hu.2.trans_le h₂) p ((fine_some I T).mpr ⟨_,rfl,hp⟩)),
    lt_of_le_of_lt (le_of_not_gt fun hlt =>
      hh.middle _ (h₁.trans_le hv.1) hlt q ((fine_some I T).mpr ⟨_,rfl,hq⟩)) hv.2⟩

theorem middle_off (h : 𝐏) (he : 𝔈) (l₁ : ι → Pick Y) (i : ι) :
    Pulse.central C₀ l₁ s₀ i = 0 := by
  have hx (s : Strip X I (side n)) (b : Bool) (hs : shows I T s (τ₁,M.mid b)) :
      Pulse.unit s₀ s = 0 := by
    obtain ⟨hl,hr⟩ := middle_limits h hs
    refine ite_eq_right fun e => ?_
    subst s
    exact he.elim hl.not_gt hr.not_ge
  rw [Pulse.central]
  split
  · rw [hx _ _ (h.geom.shows.gain _),hx _ _ (h.geom.shows.loss _),sub_zero]
  rfl

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
