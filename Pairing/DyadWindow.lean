module

public import Pairing.DyadTime
public import Pairing.DyadGood
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic windows at a real time on a nonuniform mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : ℕ → Finset B} {h : ℕ → ℝ}
local notation "w₀" => (fun i => feePeak 𝒮 p u (D (i+1) \ D i) (h i))

variable {a : ℝ}

def bands (d : B → ℕ) (u : B → ℝ) (a : ℝ) (h : ℕ → ℝ) : ℕ → Finset B
  | 0 => ∅
  | j+1 => period d u a (a+6*(h j)^2)

theorem bands_monotone (d : B → ℕ) (u : B → ℝ) (a : ℝ)
    (hs : ∀ j, 1 ≤ h j) (hd : ∀ j, 2*h j ≤ h (j+1)) :
    Monotone (bands d u a h) := by
  refine monotone_nat_of_le_succ fun j => ?_
  cases j with
  | zero => exact empty_subset _
  | succ j =>
    intro b hb
    obtain ⟨_,hb,hb'⟩ := mem_filter.mp hb
    have hh := pow_le_pow_left₀ (zero_le_one.trans (hs j))
      (show h j ≤ h (j+1) by linarith only [hs j,hd j]) 2
    exact mem_filter.mpr ⟨mem_univ _,hb,hb'.trans_le (by linarith only [hh])⟩

theorem bands_peaks (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : ∀ b, u b ≤ 1) (hi : Function.Injective d) (hs : ∀ j, 1 ≤ h j)
    (hd : ∀ j, 2*h j ≤ h (j+1)) (a : ℝ) (m : ℕ) (hK : 0 ≤ K) :
    restricted (drift p) u (fun w => ¬manyPeaks (cuts d) p u (bands d u a h) h m K w) ≤
      (shellCost I)^(2*m) * Real.exp (-(K*m)) := by
  refine good_scales hp hu (cuts_ordered d) (bands_monotone d u a hs hd) rfl hs hd ?_ hK
  intro j _
  rw [bands]
  have hh := one_le_pow₀ (hs j) (n := 2)
  exact (period_upper hi hu hc (a := a) (c := a+6*(h j)^2) (by linarith only [hh])).trans
    (by linarith only [hh])

end AH.Census.Group.Heat.Motion
