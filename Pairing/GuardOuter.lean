module

public import Pairing.GuardScreen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An interval meeting a boundary has no active clock stage in an interior bin -/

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
local notation "b₀" => (fun b => Bin.first (A b))
local notation "R₀" => Ribbon S A L
local notation "π₀" => pinSlot X I

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "𝓘" => Within X I S τ₀ τ₁
local notation "ξ₀" => Wire.zIndex n u₀

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}
local notation "𝖯" => Prepared j δ F c₀ S A T₀ K L h t U β η

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝐭" => Sweep.Panel.track T₀

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}
local notation "𝔔" => Pulse.shows I T₀ s₀ u₂

def Observed (T : Record X (side n)) (A : B → Bin n) (x : X) :=
  ∀ b, ∃ i p, i < (A b).len ∧ T ((A b).stage i) = some (x,p)

def outsideBins (T : Record X (side n)) (A : B → Bin n) (s : Strip X I (side n)) :=
  ∀ b, b ∉ edgeTimes (fun b => (A b).first) →
    ∀ u ∈ Sweep.Panel.track T s, Wire.zIndex n u ∉ (A b).indices

def EndsOnly (T : Record X (side n)) (A : B → Bin n) (A' : C → Bin n)
    (s : Strip X I (side n)) := outsideBins T A s ∧ outsideBins T A' s

omit [Nonempty J] [Fintype I] [Fintype X] in
theorem observed_of (h : 𝖯) (r : R₀) (hj : F c' = c₀) : Observed T₀ A (j c') :=
  fun b => by
    obtain ⟨i,p,hi,hp,_⟩ := first_read (r.fill.1.sub b) (r.long b) (h.clean.read.pins b) hj
    exact ⟨i,p,hi,hp⟩

theorem track_inside (h : uncolored I T₀ s₀) (hu : u₀ ∈ 𝐭 s₀) :
    s₀.lo < π₀ u₀ ∧ π₀ u₀ < s₀.hi := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨i,hi,he⟩ := (fine_some I T₀).mp h.first
  obtain ⟨j,hj,_⟩ := (fine_some I T₀).mp h.last
  obtain ⟨ht,h₁,h₂⟩ := (Panel.active h (.inr s₀.site)).mp hu
  have hn : u₀ ≠ i := by rintro rfl; rw [ht] at he; contradiction
  rw [← hi] at h₁
  rw [← hj] at h₂
  have hh := (Sweep.slot_mem hn).mp ⟨h₁,h₂⟩
  rw [← hi,← hj]
  exact ⟨pins_strict X I hh.1,pins_strict X I hh.2⟩

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem bin_read (r : R₀) (hx : ξ₀ ∈ (A b).indices) :
    (A b).first ≤ u₀.val ∧ u₀.val < (A b).stop := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hx
  have hh : (A b).stage i = u₀ := by rw [Bin.stage,he,Equiv.symm_apply_apply]
  rw [← hh]; exact r.where_in (mem_range.mp hi)

omit [Fintype X] [AddCommGroup X] in
theorem interior_slot (r : R₀) (ho : Observed T₀ A x)
    (hx : ξ₀ ∈ (A b).indices) (he : b ∉ edgeTimes b₀) :
    (∃ i p, Wire.zIndex n i ∈ S ∧ T₀ i = some (x,p) ∧ i < u₀) ∧
    (∃ i p, Wire.zIndex n i ∈ S ∧ T₀ i = some (x,p) ∧ u₀ < i) := by
  rw [edge_iff] at he
  push Not at he
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := he
  obtain ⟨i,p,hi,hp⟩ := ho j
  obtain ⟨l,q,hl,hq⟩ := ho k
  have h₁ := bin_read r hx
  have h₂ := r.where_in (i := j) hi
  have h₃ := r.where_in (i := k) hl
  have h₀ (b : B) : 0 < (A b).len := by have := r.long b; have := r.pos; omega
  have hj' := r.separate (show j ≠ b from fun e => by subst j; exact lt_irrefl _ hj)
    (h₀ j) (h₀ b) hj
  have hk' := r.separate (show b ≠ k from fun e => by subst k; exact lt_irrefl _ hk)
    (h₀ b) (h₀ k) hk
  exact ⟨⟨_,p,r.sub hi,hp,h₂.2.trans_le (hj'.trans h₁.1)⟩,
    ⟨_,q,r.sub hl,hq,h₁.2.trans_le (hk'.trans h₃.1)⟩⟩

theorem boundary_outside (r : R₀) (hr : 𝓘) (ho : Observed T₀ A s₀.site)
    (hs : 𝔔) (he : u₂.1 ≤ τ₀ ∨ τ₁ ≤ u₂.1) : outsideBins T₀ A s₀ := by
  intro b hb u hu hv
  obtain ⟨⟨i,p,hi,hp,h₁⟩,⟨j,q,hj,hq,h₂⟩⟩ := interior_slot r ho hv hb
  have hl := track_inside hs.1 hu
  have ht := holds_iff.mp hs.2
  obtain ⟨_,_,hh⟩ := hs.1
  rcases he with he|he
  · exact hh.middle _ (ht.2.1.trans_le (he.trans ((hr.exacts _).mp hi).1))
      ((pins_strict X I h₁).trans hl.2) p ((fine_some I T₀).mpr ⟨_,rfl,hp⟩)
  exact hh.middle _ (hl.1.trans (pins_strict X I h₂))
    (((hr.exacts _).mp hj).2.trans_le (he.trans ht.2.2)) q ((fine_some I T₀).mpr ⟨_,rfl,hq⟩)

end Passage
end AH.Census.Group.Heat.Motion
