module

public import Pairing.RayReveal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absorption of the cumulative cost without independence at successive times -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

def Reads (f : ℕ → Ω → ℝ) (s : ℕ) (V : Ω → ℝ) :=
  ∀ o o', (∀ t ≤ s, f t o = f t o') → V o = V o'

theorem reads_gain (a : ℝ) (f : ℕ → Ω → ℝ) (s : ℕ) :
    Reads f s (gain a f s) := by
  intro o o' h
  have he (t) (ht : t ≤ s+1) : ledger a f t o = ledger a f t o' := by
    unfold ledger
    rw [sum_congr (s₁ := range t) (s₂ := range t) (f := fun i => f i o)
      (g := fun i => f i o') rfl (fun i hi => h i (by have := mem_range.mp hi; omega))]
  rw [gain,gain,he (s+1) le_rfl,he s (Nat.le_succ _)]

def Forecast (μ : Mean Ω) (f : ℕ → Ω → ℝ) (m : ℕ) (c : ℝ) :=
  ∀ s ≤ m, ∀ V, (∀ o, 0 ≤ V o) → Reads f s V →
    ∑ j ∈ range (m+1-s), μ (fun o => V o * f (s+j) o) ≤ c * μ V

theorem Forecast.moment (h : Forecast μ f m c) (hf : ∀ s ≤ m, ∀ o, 0 ≤ f s o)
    (ha : 0 ≤ a) (hc : a*c ≤ 1/2) :
    μ (ledger a f (m+1)) ≤ 2 := by
  have h₁ := μ.mono (expand f a m)
  rw [μ.add,μ.const,μ.scale,μ.total (fun s o =>
    ∑ j ∈ range (m+1-s), gain a f s o * f (s+j) o)] at h₁
  have h₂ (s) (hs : s ∈ range (m+1)) :
      μ (fun o => ∑ j ∈ range (m+1-s), gain a f s o * f (s+j) o) ≤ c * μ (gain a f s) := by
    have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
    rw [μ.total (fun j o => gain a f s o * f (s+j) o)]
    exact h s hs' _ (gain_nonneg ha hf hs') (reads_gain a f s)
  have h₃ := sum_le_sum h₂
  rw [← mul_sum,← μ.total (gain a f),μ.congr (gain_total f a m)] at h₃
  have hp : 0 ≤ μ (ledger a f (m+1)) := μ.nonneg fun _ => (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left h₃ ha,mul_le_mul_of_nonneg_right hc hp]

end AH.Cubic.RayPath
