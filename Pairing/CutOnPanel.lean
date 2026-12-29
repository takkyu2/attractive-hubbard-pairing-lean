module

public import Pairing.MoveCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choose tile potentials that depend on the starting point of the trace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Beacon GibbsTrace Wick Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

local notation "B₀" => basic P
local notation "R₀" => remainder Λ A
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {l : ℕ} (g : Spectral.Grid δ (side l)) (i : I)
local notation "Δ" => currentMatrix δ i (Prod.snd ∘ r₁) (Prod.snd ∘ c₁)
omit [LinearOrder σ] in
theorem home_near {z : Placed (Depth N (width X I)) X} {r : ℝ}
    (hr : Piece.regular r (z.tile Λ)) (u : (z.tile Λ).Port) :
    neighbors δ (z.source Λ u).2 (home z) ∧ neighbors δ (z.target Λ u).2 (home z) := by
  cases z with
  | quiet s p => cases p <;> exact ⟨.inl rfl,.inl rfl⟩
  | move s d =>
    obtain ⟨j,k,he⟩ := meet hr
    have hh : neighbors δ s.site d.site := (near_pulse (L := 0) he).1
    change s.JoinedIdx d at u
    cases u with
    | inl u => exact ⟨hh,hh⟩
    | inr u =>
      refine ⟨?_,.inl rfl⟩
      change neighbors δ (s.paired d (.inr u)).2 d.site
      rw [Span.paired,Sum.elim_inr]
      split
      · exact hh
      exact .inl rfl

def travel (v w : Labels Λ A) := (2:ℝ)^separation g (c₁ v).2 (r₁ w).2

theorem response_link [Fintype σ] {r : ℝ}
    (hd : Simple δ) (hh : Tiled ℛ Λ A) (hr : ∀ j, Piece.regular r (P j))
    (u v w : Labels Λ A) :
    |Flux.shift (B₀+R₀) (Δ (B₀+R₀))
        (rowGauge g i (c₁ u).2 Λ A) (colGauge g i (c₁ u).2 Λ A) v w| * saving l ≤
      travel g u v * (7 * (side l:ℝ) * |R₀ v w|) := by
  have he : Δ (B₀+R₀) = Δ B₀ + Δ R₀ := by
    ext a b
    simp [currentMatrix,mul_add]
  rw [he,Flux.shift_add,baseline g i _ hd hh,zero_add,Flux.shift_apply,currentMatrix,
    Matrix.of_apply,← sub_mul,abs_mul,mul_right_comm,← mul_assoc]
  by_cases hz : R₀ v w = 0
  · rw [hz,abs_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (pivot_error g i (c₁ u).2 hd
    (home_near (z := A v.1) (hr v.1) v.2).1 (home_near (z := A w.1) (hr w.1) w.2).2
    (near_pulse (L := 0) (persists hz)).1) (abs_nonneg _)

end AH.Sweep.Panel
