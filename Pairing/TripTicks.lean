module

public import Pairing.TripDial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The microscopic law on actual moving bins of an individual word -/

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

abbrev Steps (w : Word B I) := {b : B // w b ≠ none}

abbrev Slots (A : B → Bin n) (w : Word B I) := ∀ l : Steps w, Fin (A l.val).len

abbrev hop (a : Dial n X J) (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (l : Steps w) : Leap B J :=
  let y := beforeBin A δ x w l.val
  ⟨l.val,invFun a.e y,invFun a.e (y + direction δ (w l.val))⟩

def timing (a : Dial n X J) (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (z : Slots A w) :=
  ∏ l : Steps w, chooseTime a.T (A l.val) a.R (hop a A δ x w l).arrival
    (hop a A δ x w l).departure a.t a.β a.h (z l)

def rate (a : Dial n X J) (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (l : Steps w) :=
  liveMass a.T (A l.val) a.R (hop a A δ x w l).arrival
    (hop a A δ x w l).departure a.t a.β a.h

def Accurate (a : Dial n X J) (A : B → Bin n) (δ : I → X) (u : B → ℝ) (η : ℝ)
    (x : X) (w : Word B I) : Prop :=
  ∀ l : Steps w, |rate a A δ x w l-u l.val| < 6*η*u l.val

variable {z : Slots A w}
local notation "g₀" => hop a A δ x w
local notation "W₁" => timing a A δ x w

omit [Fintype X] [Fintype I]

theorem timing_nn : 0 ≤ W₁ z := prod_nonneg fun _ _ => time_nn

theorem timing_factors :
    ∑ z, W₁ z =
      ∏ l : Steps w, ∑ i, chooseTime a.T (A l.val) a.R (g₀ l).arrival
        (g₀ l).departure a.t a.β a.h i := by
  unfold timing
  exact (Fintype.prod_sum (κ := fun l : Steps w => Fin (A l.val).len)
    (f := fun l => chooseTime a.T (A l.val) a.R (g₀ l).arrival (g₀ l).departure a.t a.β a.h)).symm

theorem timing_sub : ∑ z, W₁ z ≤ 1 := by
  rw [timing_factors]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => time_nn) (fun _ _ => sum_chooseTime)

theorem timing_one (hη : 0 < η) (he : 12*η ≤ 1) (ha : Accurate a A δ u η x w) :
    ∑ z, W₁ z = 1 := by
  rw [timing_factors]
  exact prod_eq_one fun l _ => a.exact (drift hη he (ha l)).2.1.ne'

theorem timing_support (hz : W₁ z ≠ 0) (l : Steps w) :
    (z l).val ∈ choices (A l.val) a.R (g₀ l).arrival (g₀ l).departure a.h ∧ liveAmplitude a.T (A l.val) a.R (g₀ l).arrival (g₀ l).departure a.t a.β (z l).val ≠ 0 ∧ liveMass a.T (A l.val) a.R (g₀ l).arrival (g₀ l).departure a.t a.β a.h ≠ 0 := by
  apply a.support
  exact fun hn => hz (prod_eq_zero (mem_univ l) hn)

end Passage
end AH.Census.Group.Heat.Motion
