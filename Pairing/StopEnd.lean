module

public import Pairing.StopPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exponential maximum at an endpoint with smoothing time left after stopping -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

open Stopping

variable {𝒮 : Finset (Finset B)} {D : Finset (Log B I)}
  {f : B → Option (Dir I) → ℝ} {a : ℝ}

include g in
theorem future (hr : ∀ j, 1/2 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) {S : Finset B}
    (ht : 2*σ^2 ≤ Θ - elapsed u S) (y : X) :
    massAt δ r (quiet S u) y ≤ (8/σ)^Fintype.card I := by
  apply upper g hr (by norm_num) _ _ hs hL _ y
  · intro b; unfold quiet; split; exact le_rfl; exact hu _
  · intro b; unfold quiet; split
    · simp
    linarith only [hl b]
  rw [time_rest]
  linarith only [ht]

include g in
theorem future_sum (hr : ∀ j, 1/2 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hd : Front D)
    (ht : ∀ p ∈ D, 2*σ^2 ≤ Θ - elapsed u p.1) (y : X) :
    restricted r u (fun w => Stopping.present D w ∧ dest δ w = y) ≤
      (∑ p ∈ D, prefixMass (draw r u) p) * (8/σ)^Fintype.card I := by
  have hp := draw_sub (fun j => (by norm_num : (0:ℝ) ≤ 1/2).trans (hr j)) hu
  rw [front_end hd,Finset.sum_mul]
  exact sum_le_sum fun p h => mul_le_mul_of_nonneg_left (future g hr hu hl hs hL (ht p h) _)
    (prefix_nn hp.1 _)

include g in
theorem maximal_end (hr : ∀ j, 1/2 ≤ r j) (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hc : Ordered 𝒮)
    (ht : ∀ S ∈ 𝒮, 2*σ^2 ≤ Θ - elapsed u S)
    (hf : ∀ b, ∑ v, draw r u b v * Real.exp (f b v) ≤ 1)
    {E : Word B I → Prop} (he : ∀ w, E w → ∃ S ∈ 𝒮, crosses f a S w) (y : X) :
    restricted r u (fun w => E w ∧ dest δ w = y) ≤
      Real.exp (-a) * (8/σ)^Fintype.card I := by
  have hr' (j) : 0 ≤ r j := (by norm_num : (0:ℝ) ≤ 1/2).trans (hr j)
  have hd := first_front none hc (crosses_local f a)
  apply le_trans _ (mul_le_mul_of_nonneg_right (stopped_sum none hc (draw_sub hr' hu) hf a)
    (by positivity))
  apply le_trans _ (future_sum g hr hu hl hs hL hd (fun _ h => ht _ (mem_filter.mp h).2.1) y)
  exact restricted_le hr' hu fun w h => ⟨(first_hit none (crosses_local f a) w).mpr (he _ h.1),h.2⟩

end AH.Census.Group.Heat.Motion
