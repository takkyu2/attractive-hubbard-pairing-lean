module

public import Pairing.SizeFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a mesh simultaneously for all admissible displacements -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
local notation "α₀" => floorMass I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "Θ" => ∑ b, u b

variable (h : Bench I A M a R σ H D q)
include h

theorem Bench.timetable (hL : σ ≤ L) (hroom : 2*(H*σ) ≤ L)
    (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hc : ∀ b, u b ≤ η) (hr : ∀ b, 2*d₀*u b ≤ 1) (hm : mesh I u ≤ α₀/(4*σ^d₁))
    (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2) :
    Timetable I L A d u a R σ H D q η := by
  have hσ := h.pos_scale
  have hs : 1 ≤ σ^2 := one_le_pow₀ h.size
  refine ⟨hd,mul_nonneg h.nonneg hσ.le,hη,hc,?_⟩
  intro v hv
  refine ⟨⟨h.size,hL,ht,ht',h.slow,hv,hm,h.tube,hroom,?_⟩,
    ⟨h.drift ht hv,h.rate,h.rate_le,hu,hr,?_,half_pos hσ,?_,h.initial,?_,?_,?_,
      h.centered ht hv⟩,h.supply hL ht hm hv,h.durations ht ht' hv⟩
  · intro b; linarith only [hc b,hη',ht,hs]
  · intro b; linarith only [hc b,hη']
  · linarith only [hL,hσ]
  · linarith only [h.time,ht]
  · linarith only [ht,sq_nonneg σ]
  exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hL _) (by norm_num))

theorem Bench.refine :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 ≤ η → η ≤ η₀ →
      ∀ (L : ℕ) (B : Type) [Fintype B] (d : B → ℕ) (u : B → ℝ),
      σ ≤ L → 2*(H*σ) ≤ L → Function.Injective d →
      (∀ b, 0 ≤ u b) → (∀ b, u b ≤ η) → 2*σ^2 ≤ ∑ b, u b → (∑ b, u b) ≤ 4*σ^2 →
      Timetable I L A d u a R σ H D q η := by
  obtain ⟨η₀,hη₀,he⟩ := choose_mesh I h.pos_scale
  refine ⟨min η₀ (1/2),by positivity,?_⟩
  intro η hη he' L B _ d u hL hroom hd hu hc ht ht'
  obtain ⟨hl,hm⟩ := he B u hu (fun b => (hc b).trans (he'.trans (min_le_left ..))) ht'
  exact h.timetable hL hroom hd hu hη (he'.trans (min_le_right ..)) hc hl hm ht ht'

end AH.Census.Group.Heat.Motion
