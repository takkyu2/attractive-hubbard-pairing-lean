module

public import Pairing.PulseRoute
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical realizations of a word and both halves of a timed route -/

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
local notation "α₁" => scanDial j S T t β h
local notation "Λ₁" => lines δ t U μ β T'
local notation "ℛ" => (Finset.image g univ)

local notation "R₁" => spells j S T A δ x w h z g
variable {v : Route X I A A'}

def copy (a : Dial n X J) (A : B → Bin n) (δ : I → X)
    (T' : Record X (side n)) (S : Finset (Coord n)) (t β : ℝ) (x : X)
    (w : Word B I) (z : Slots A w) (V : Finset (Block X I n)) :=
  a = scanDial a.e S a.T t β a.h ∧ Layout S A ∧ sameClock a.T T' ∧
  strand a.e (fun _ => ()) () A δ x w ∧
  ∃ g, spells a.e S a.T A δ x w a.h z g ∧ V = univ.image g

local notation "𝓒" => copy a A δ T' S t β x w z V

theorem spells.copy_of (hp : R₁) (hd : Layout S A) (hc : sameClock T T')
    (hw : strand j F c₀ A δ x w) : copy α₁ A δ T' S t β x w z ℛ := by
  refine ⟨rfl,hd,hc,?_,g,hp,rfl⟩
  intro l
  obtain ⟨⟨a,ha,_⟩,⟨a',ha',_⟩⟩ := hw l
  exact ⟨⟨a,ha,rfl⟩,⟨a',ha',rfl⟩⟩

theorem copy.bill (hc : 𝓒) (hs : Simple δ) (hz : timing a A δ x w z ≠ 0) :
    Pulse.Product Λ₁ V (pulses a A δ x w z) ∧ confined I S V := by
  obtain ⟨ha,hd,hc,hw,g,hg,rfl⟩ := hc
  rw [ha] at hz ⊢
  exact hg.bill hd hw hs hz hc

theorem copy.recover {z' : Slots A w} (h₁ : 𝓒)
    (h₂ : copy a A δ T' S t β x w z' V') (he : V ⊆ V') : z = z' := by
  obtain ⟨_,hd,_,_,g,hg,rfl⟩ := h₁
  obtain ⟨_,_,_,_,g',hg',rfl⟩ := h₂
  exact hg.recover hg' hd he

def written (a : Dial n X J) (a' : Dial n X J') (A : B → Bin n) (A' : C → Bin n)
    (δ : I → X) (T' : Record X (side n)) (S S' : Finset (Coord n)) (t β : ℝ) (x : X)
    (v : Route X I A A') (V : Finset (Block X I n)) :=
  ∃ V₁ V₂, copy a A δ T' S t β x v.1.2.2.1 v.2.1 V₁ ∧
    copy a' A' δ T' S' t β v.1.2.1 v.1.2.2.2 v.2.2 V₂ ∧ V = V₁ ∪ V₂

theorem written.bill (hw : written a a' A A' δ T' S S' t β x v V) (hd : Disjoint S S')
    (hs : Simple δ) (hz : timing a A δ x v.1.2.2.1 v.2.1 ≠ 0)
    (hz' : timing a' A' δ v.1.2.1 v.1.2.2.2 v.2.2 ≠ 0) :
    Pulse.Product Λ₁ V (product a a' A A' δ x v) := by
  obtain ⟨V₁,V₂,h₁,h₂,rfl⟩ := hw
  obtain ⟨ha,hc⟩ := h₁.bill (μ := μ) hs hz
  obtain ⟨hb,hc'⟩ := h₂.bill (μ := μ) hs hz'
  exact ha.join hb (hc.disjoint hc' hd)

end Passage
end AH.Census.Group.Heat.Motion
