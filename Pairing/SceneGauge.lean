module

public import Pairing.EditionLaw
public import Pairing.ExamAxis
public import Pairing.EditionCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Read a common axis on the positive mass records in each class -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}

variable {u v : E → C} {L : ℕ} {base : C → ℤ} {jump : E → ℤ} {ε : ℝ}

namespace Scene

def turn (s : Scene C X I n) (δ : I → X) (t U μ β : ℝ) (i₀ : I)
    (L : ℕ) (r : s.L.Perm) (f : s.L.Paths) :=
  β * Sweep.score δ t U μ β i₀ (s.full r (shut _) f) / L

structure Gauge (s : Scene C X I n) (δ : I → X) (t U μ β : ℝ) (i₀ : I)
    (u v : E → C) (L : ℕ) (base : C → ℤ) (jump : E → ℤ) (ε : ℝ) where
  start : s.L.I → ℤ
  finish : s.L.Y → ℤ
  chart : Assigned.Chart u v s.L.d L finish base jump
  rise : s.L.Paths → s.L.I → ℤ
  short : ∀ r f, s.possible r (shut _) f → ∀ i, Assigned.From L (start i)
    (finish (r i)) (rise f i)
  read : ∀ r f, s.possible r (shut _) f →
    (spacetime δ t U μ β i₀ (s.full r (shut _) f)).det ≠ 0 →
    |s.turn δ t U μ β i₀ L r f - s.turn δ t U μ β i₀ L s.start s.initial -
      (((∑ i, rise f i : ℤ):ℝ)/L - ((∑ i, rise s.initial i : ℤ):ℝ)/L)| ≤ ε/L

end Scene

namespace Edition

variable [Fintype Ω] {D₀ : Edition C J Ω δ n t U μ β i₀}
  (H : ∀ j, (D₀.scene j).Gauge δ t U μ β i₀ u v L base jump ε)
local notation "𝕍" => D₀.stencil.album

def lifts : (𝕍).Lifts u v L jump where
  start j := (H j).start
  finish j := (H j).finish
  base := base
  chart j := (H j).chart
  rise j _ f := (H j).rise f
  short j r f h := (H j).short r f (D₀.live r f h).1.2

theorem read_lifts : (lifts H).error (D₀.turns L) (2*(ε/L)) := by
  intro j r f r' f' h h'
  obtain ⟨ha,hm⟩ := D₀.live r f h
  obtain ⟨ha',hm'⟩ := D₀.live r' f' h'
  have h₁ := abs_le.mp ((H j).read r f ha.2 hm)
  have h₂ := abs_le.mp ((H j).read r' f' ha'.2 hm')
  change |(D₀.scene j).turn δ t U μ β i₀ L r f - (D₀.scene j).turn δ t U μ β i₀ L r' f' -
    (((∑ i, (H j).rise f i : ℤ):ℝ)/L - ((∑ i, (H j).rise f' i : ℤ):ℝ)/L)| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩

end Edition

end AH.Fibre.Lane
