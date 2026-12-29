module

public import Pairing.TripClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-body weights with normalized clock offsets and possibly soft exterior penalties -/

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

variable {Γ : Trip X B C I → Type} [∀ t, Fintype (Γ t)]
    {W : (Σ t, Γ t) → ℝ} {t : Trip X B C I}

variable {H₁ K₁ : (Σ t, Γ t) → ℝ}

def debit (F : Trip X B C I → ℝ) (H₁ K₁ : (Σ t, Γ t) → ℝ) (v : Σ t, Γ t) :=
  F v.1 * H₁ v * K₁ v

structure Priced (F : Trip X B C I → ℝ) (H₁ K₁ : (Σ t, Γ t) → ℝ) : Prop where
  nn : ∀ t, 0 ≤ F t
  clk : ∀ v, 0 ≤ H₁ v
  sub : ∀ t, subtotal H₁ t ≤ 1
  pen : ∀ v, K₁ v ∈ Set.Icc (0:ℝ) 1

variable {F : Trip X B C I → ℝ} (h : Priced F H₁ K₁)
include h

omit [Fintype I] [Fintype B] [Fintype C] [Fintype X] [AddCommGroup X] in
theorem Priced.nonneg (v) : 0 ≤ debit F H₁ K₁ v :=
  mul_nonneg (mul_nonneg (h.nn _) (h.clk _)) (h.pen _).1

omit [Fintype I] [Fintype B] [Fintype C] [Fintype X] [AddCommGroup X] in
theorem Priced.ceiling (t) : subtotal (debit F H₁ K₁) t ≤ F t := by
  refine le_trans (sum_le_sum fun v _ => mul_le_of_le_one_right
    (mul_nonneg (h.nn t) (h.clk ⟨t,v⟩)) (h.pen _).2) ?_
  dsimp only
  rw [← mul_sum]
  exact mul_le_of_le_one_right (h.nn t) (h.sub t)

omit [Fintype I] [Fintype B] [Fintype C] [Fintype X] [AddCommGroup X] in
theorem Priced.floor {G : Trip X B C I → ℝ}
    (he : G t ≠ 0 → G t = F t ∧ subtotal H₁ t = 1 ∧
      ∀ v, H₁ ⟨t,v⟩ ≠ 0 → K₁ ⟨t,v⟩ = 1) : G t ≤ subtotal (debit F H₁ K₁) t := by
  by_cases ht : G t = 0
  · rw [ht]; exact sum_nonneg fun _ _ => h.nonneg _
  obtain ⟨ha,hb,hc⟩ := he ht
  rw [ha,← mul_one (F t),← hb,subtotal,mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : H₁ ⟨t,v⟩ = 0
  · simp [debit,hv]
  simp [debit,hc v hv]

end Passage
end AH.Census.Group.Heat.Motion
