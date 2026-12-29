module

public import Pairing.TrafRules
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform bounds on all nonzero entries required for one-path comparison -/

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

variable {Ω : Type} {g : Spectral.Grid δ L}
local notation "Γ₇" => regime I m σ

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "W₀" => Table.weight M₀ i l
local notation "K₀" => R.pass m σ D H η i l

def moves (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  ⌈(regime I m σ).n * (regime I m σ).hops⌉₊

omit [Fintype X]

theorem few {w : Word B I} {t : Traffic B X} {a : Dial n X J}
    (hu : ∀ b, 0 ≤ u b) (he : (∑ b, u b) ≤ 4*σ^2)
    (hp : accepts A δ u t a m σ D H η x w) :
    jumps univ w ≤ moves I m σ := by
  have hl : ∑ b, u b < ((Γ₇).n:ℝ) := he.trans_lt regime_long
  exact Nat.cast_le (α := ℝ) |>.mp
    ((paced_total hu hl hp.1.1.1.1.1).trans (Nat.le_ceil _))

theorem paid (hv : W₀ v ≠ 0) : K₀ v := ((M₀).supported hv).1

theorem grade (hl : (∑ b, R.u b) ≤ 4*σ^2) (hr : (∑ b, R.u' b) ≤ 4*σ^2)
    (hv : W₀ v ≠ 0) : (M₀).graded η (2*moves I m σ) i l v := by
  obtain ⟨_,ha,hb,_⟩ := R.paid hv
  refine ⟨ha.2.2,hb.2.2,?_⟩
  rw [two_mul]
  exact add_le_add (few R.time hl ha) (few R.time' hr hb)

end Rules
end Passage
end AH.Census.Group.Heat.Motion
