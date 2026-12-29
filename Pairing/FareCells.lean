module

public import Pairing.FareSparse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allowed destinations and the ordinary and shortcut cell distances -/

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

open AH.Label
variable {Ω E : Type} [Fintype Ω] [Fintype E] [Fintype ι] [Fintype Y]
    {src dst : E → Ω} {o : ι → Ω} {e₀ : Y → Ω} {pins : Bool → Ω}
    {r₀ r₁ r₂ b₁ N₀ N₁ : ℕ} {q : ℝ} {d₀ ρ : Ω → Ω → ℕ}

structure Cells (ι Y Ω : Type) where
  origin : ι → Ω
  target : Y → Ω
  pin : Bool → Ω
  dist : Ω → Ω → ℕ
  home : ℕ
  walk : ℕ

namespace Cells
variable (C₀ : Cells ι Y Ω)

def reaches (i : ι) (a : Ω) := C₀.dist (C₀.origin i) a ≤ C₀.home

def permit (i : ι) (l : Pick Y) : Prop :=
  match l.s with
  | none => C₀.dist (C₀.origin i) (C₀.target l.y) ≤ C₀.walk
  | some z => C₀.reaches i (C₀.pin z) ∧ C₀.pin (!z) = C₀.target l.y

omit [Fintype Ω] [Fintype E] [Fintype ι] [Fintype Y] in
theorem covers (h : Veil.Measure C₀.dist) (hw : C₀.home + r₀ ≤ C₀.walk)
    (he : ∀ e, C₀.dist (src e) (dst e) ≤ r₀) (y : Y)
    (ha : possible src dst C₀.pin C₀.reaches i (C₀.target y)) :
    C₀.permit i ⟨y,none⟩ := by
  change C₀.dist (C₀.origin i) (C₀.target y) ≤ C₀.walk
  obtain ⟨l,b,hl,hy⟩ := ha
  rw [← hy]
  have hr : C₀.home ≤ C₀.walk := by omega
  rcases l with z|a|e
  · exact le_trans hl hr
  · exact le_trans hl hr
  rcases hl with h'|h' <;> cases b
  · exact le_trans h' hr
  · exact (h.tri _ (src e) _).trans ((add_le_add h' (he e)).trans hw)
  · have hh := he e
    rw [h.symm] at hh
    exact (h.tri _ (dst e) _).trans ((add_le_add h' hh).trans hw)
  exact le_trans h' hr

omit [Fintype Ω] [Fintype ι] [Fintype Y] in
theorem close (h : Veil.Measure ρ) (hr : ∀ a b, ρ a b ≤ C₀.dist a b)
    (hp : ∀ z, ρ (C₀.pin z) (C₀.pin (!z)) = 0) (hw : C₀.home ≤ C₀.walk)
    (ha : C₀.permit i l) :
    ρ (C₀.target l.y) (C₀.origin i) ≤ C₀.walk := by
  rw [h.symm]
  unfold permit at ha
  cases hh : l.s with
  | none =>
    rw [hh] at ha
    exact (hr _ _).trans ha
  | some z =>
    rw [hh] at ha
    change C₀.reaches i (C₀.pin z) ∧ C₀.pin (!z) = C₀.target l.y at ha
    rw [← ha.2]
    refine (h.tri _ (C₀.pin z) _).trans ?_
    rw [hp,add_zero]
    exact (hr _ _).trans (le_trans ha.1 hw)
end Cells

end Table
end Passage
end AH.Census.Group.Heat.Motion
