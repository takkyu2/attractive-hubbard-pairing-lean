module

public import Pairing.MotionPush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exponential maximal bound for each signed displacement, including at fixed endpoints -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
variable {𝒮 : Finset (Finset B)} {a R : ℝ}
open Stopping

def lifted (S : Finset B) (w : Word B I) (i : I) := ∑ b ∈ S, hop (w b) i

def dev (p : I → ℝ) (u : B → ℝ) (S : Finset B) (w : Word B I) (i : I) :=
  (lifted S w i:ℝ) - 2 * elapsed u S * p i

omit [Fintype I] [Fintype B] [NeZero L] in
theorem walked_project (S : Finset B) (w : Word B I) (i : I) :
    g.lay.symm (walked δ S w) i = (lifted S w i : ZMod L) := by
  simp only [walked,lifted,map_sum,Finset.sum_apply,project_hop,Int.cast_sum]

omit [Fintype B] in
theorem read_sum (u : B → ℝ) (i : I) (p : I → ℝ) (q : ℝ) (S : Finset B) (w : Word B I) :
    ∑ b ∈ S, read u i p q b (w b) = q * dev p u S w i - 2 * q^2 * elapsed u S := by
  have he (v : Option (Dir I)) : direction (countAt I i q) v = q * (hop v i : ℝ) := by
    rw [dot_hop]
    simp [countAt]
  simp only [read,he,dev,lifted,Int.cast_sum,elapsed,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

def deviates (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ) (i : I) (q a : ℝ)
    (w : Word B I) := ∃ S ∈ 𝒮, a ≤ q * dev p u S w i

omit [Fintype B] in
theorem deviation_cross {i : I} {w : Word B I}
    (ht : ∀ S ∈ 𝒮, elapsed u S ≤ T) (h : deviates 𝒮 p u i q a w) :
    ∃ S ∈ 𝒮, crosses (read u i p q) (a - 2*q^2*T) S w := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨S,hS,?_⟩
  rw [crosses,read_sum]
  exact sub_le_sub he (mul_le_mul_of_nonneg_left (ht _ hS) (by positivity))

theorem deviation (hp : ∀ i, |p i| ≤ 1/2) (hq : |q| ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hc : Ordered 𝒮) (ht : ∀ S ∈ 𝒮, elapsed u S ≤ T)
    (i : I) (a : ℝ) :
    restricted (drift p) u (deviates 𝒮 p u i q a) ≤ Real.exp (-(a-2*q^2*T)) :=
  maximal none hc (draw_sub (drift_nn hp) hu) (read_sub hp hq hu i) _
    (E := deviates 𝒮 p u i q a) (fun _ => deviation_cross ht)

include g in
theorem deviation_end (hp : ∀ i, |p i| ≤ 1/2) (hq : |q| ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (hc : Ordered 𝒮) (ht : ∀ S ∈ 𝒮, elapsed u S ≤ T) (he : 2*σ^2 ≤ Θ-T)
    (i : I) (a : ℝ) (y : X) :
    restricted (drift p) u (fun w => deviates 𝒮 p u i q a w ∧ dest δ w = y) ≤
      Real.exp (-(a-2*q^2*T)) * (8/σ)^Fintype.card I :=
  maximal_end g (drift_half hp) hu hl hs hL hc (fun _ h => he.trans (sub_le_sub le_rfl (ht _ h)))
    (read_sub hp hq hu i) (fun _ => deviation_cross ht) y

end AH.Census.Group.Heat.Motion
