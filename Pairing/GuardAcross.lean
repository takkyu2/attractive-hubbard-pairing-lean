module

public import Pairing.GuardSides
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two ordered observed bins separate strips at different cuts -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "R₀" => Ribbon S A L
local notation "π₀" => pinSlot X I

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "𝓘" => Within X I S τ₀ τ₁

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝐭" => Sweep.Panel.track T₀

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}
local notation "𝔏" => Observed T₀ A
local notation "𝔔" => Pulse.shows I T₀ s₀ u₂

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}

variable {u₃ : Node X I (side n)}
local notation "𝔗" => Pulse.shows I T₀ s₁ u₃

def twoBins (A : B → Bin n) := ∃ i j, (A i).first < (A j).first

theorem separator (hs : 𝔔) (ht : 𝔗) (r : R₀) (hr : 𝓘) (hb : twoBins A)
    (ho : 𝔏 u₂.2) (ho' : 𝔏 u₃.2) (hl : u₂.1 ≤ τ₀) (hh : τ₁ ≤ u₃.1) :
    s₀.hi < s₁.lo := by
  obtain ⟨i,j,hj⟩ := hb
  obtain ⟨a,p,ha,hp⟩ := ho i
  obtain ⟨b,q,hb,hq⟩ := ho' j
  have he : (A i).stage a < (A j).stage b :=
    (r.moments (u := ⟨a,ha⟩) (v := ⟨b,hb⟩) (fun e => by subst j; exact lt_irrefl _ hj)).mpr hj
  have hl' := (hr.exacts _).mp (r.sub (i := i) ha)
  have hh' := (hr.exacts _).mp (r.sub (i := j) hb)
  obtain ⟨hs₀,hs₁,_⟩ := holds_iff.mp hs.2
  obtain ⟨ht₀,_,ht₁⟩ := holds_iff.mp ht.2
  obtain ⟨_,_,hs⟩ := hs.1
  obtain ⟨_,_,ht⟩ := ht.1
  rw [← hs₀] at hp
  rw [← ht₀] at hq
  have h₁ : s₀.hi ≤ π₀ ((A i).stage a) := le_of_not_gt fun hn =>
    hs.middle _ (hs₁.trans_le (hl.trans hl'.1)) hn p ((fine_some I T₀).mpr ⟨_,rfl,hp⟩)
  have h₂ : π₀ ((A j).stage b) ≤ s₁.lo := le_of_not_gt fun hn =>
    ht.middle _ hn (hh'.2.trans_le (hh.trans ht₁)) q ((fine_some I T₀).mpr ⟨_,rfl,hq⟩)
  exact lt_of_le_of_lt h₁ ((pins_strict X I he).trans_le h₂)

omit [AddCommGroup X] in
theorem different (h : s₀.hi < s₁.lo) : s₀ ≠ s₁ := by
  rintro rfl
  exact (not_lt_of_ge ((s₀.loc 0).1.le.trans (s₀.loc 0).2)) h

theorem different_times (hs : uncolored I T₀ s₀) (ht : uncolored I T₀ s₁)
    (h : s₀.hi < s₁.lo) : Disjoint (𝐭 s₀) (𝐭 s₁) := by
  apply disjoint_left.mpr
  intro u hu hv
  exact lt_irrefl _ (((track_inside hs hu).2.trans h).trans (track_inside ht hv).1)

structure Spaced (T : Record X (side n)) (C : Socket ι Ξ (Strip X I (side n))) : Prop where
  planes : C.Planes
  full : ∀ i y, Disjoint (Sweep.Panel.track T (C.early i)) (Sweep.Panel.track T (C.late y))
  first : ∀ i b, Disjoint (Sweep.Panel.track T (C.early i)) (Sweep.Panel.track T (C.gain b))
  last : ∀ y b, Disjoint (Sweep.Panel.track T (C.late y)) (Sweep.Panel.track T (C.loss b))

theorem same_pin (hs : 𝔔) (ht : 𝔗) (he : s₀ = s₁) : u₂.2 = u₃.2 :=
  (holds_iff.mp hs.2).1.symm.trans ((congrArg Span.site he).trans (holds_iff.mp ht.2).1)

end Passage
end AH.Census.Group.Heat.Motion
