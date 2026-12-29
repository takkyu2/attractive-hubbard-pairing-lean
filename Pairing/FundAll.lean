module

public import Pairing.LinearCuts
public import Pairing.Excess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing one clock threshold for all possible ordered seed lists -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess

open Filter

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {L w : ℕ} [NeZero L] [NeZero w] (g : Grid δ L) {t U μ β r ρ A q θ : ℝ}

def fundedLists (t U μ β : ℝ) (i : I) (w : ℕ) [NeZero w] (q r θ A : ℝ) (n : ℕ) :=
  ∀ (k : ℕ) (o : Fin k ↪ X), localCap g o w A →
    fundedLaw δ t U μ β i (seeds g o q) r (AH.Z δ t U μ β * r^k) θ n

local notation "R₀" => Heat.ratio I w q
local notation "b₀" => (4*(w:ℝ))^Fintype.card I

theorem fund_all (i : I) (hw : 4*w ≤ L) (hq : 0 < q) (h : q ≤ 1)
    (ha : 0 ≤ A) (ht : θ ∈ Set.Icc (0:ℝ) (1/4)) (hU : 0 ≤ U) (hβ : 0 ≤ β)
    (hl : Supply.Estimate g w ρ t U μ β)
    (hr : 0 < r) (he : 10^11*R₀*ρ ≤ r) (h₁ : 2^Fintype.card I * (2*R₀*(R₀*A/b₀)) ≤ r) :
    ∀ᶠ n in atTop, fundedLists g t U μ β i w q r θ A n := by
  have h' : ∀ᶠ n in atTop, ∀ k ∈ range (Fintype.card X + 1), ∀ o : Fin k ↪ X,
      localCap g o w A →
      fundedLaw δ t U μ β i (seeds g o q) r (AH.Z δ t U μ β * r^k) θ n := by
    refine (range (Fintype.card X + 1)).eventually_all.mpr fun k _ => Filter.eventually_all.mpr fun o => ?_
    by_cases hc : localCap g o w A
    · have hZ := Z_pos δ t U μ β
      filter_upwards [fund_seeds g o i hw hq h ha hc ht hU hβ hl hr he h₁
        (mul_pos hZ (pow_pos hr k))] with n hn _
      exact hn
    exact Eventually.of_forall fun _ h' => (hc h').elim
  filter_upwards [h'] with n hn k o
  have hk := Fintype.card_le_of_injective o o.injective
  rw [Fintype.card_fin] at hk
  exact hn k (mem_range.mpr (Nat.lt_succ_of_le hk)) o

end AH.Census.Group
