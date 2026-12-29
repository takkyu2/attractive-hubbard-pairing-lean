module

public import Pairing.SwarmLimit
import Mathlib.Tactic.Linarith

/-! # Microscopic cell law in the two physical geometries -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Swarm
open Spectral Cell Split

variable {K ν : ℝ}

def planarStatement (K ν ε : ℝ) [NeZero (cell K ν)] :=
  ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε → 10^24 ≤ ν*(β*scale t U) →
    ∀ l : ℕ, 4*(4*(4*cell K ν)) ≤ side l →
      Law (plane l) (4*(4*cell K ν)) (target K ν) β (H (square l) t U (chem 2 t U ν))

def cubicStatement (K ν ε : ℝ) [NeZero (cell K ν)] :=
  ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε → 10^24 ≤ ν*(β*scale t U) →
    ∀ l : ℕ, 4*(4*(4*cell K ν)) ≤ side l →
      Law (cube l) (4*(4*cell K ν)) ν β (H (cubic l) t U (chem 3 t U ν))

theorem physical (h : Small K ν) :
    letI := h.ne
    ∃ ε : ℝ, 0 < ε ∧ planarStatement K ν ε ∧ cubicStatement K ν ε := by
  let _ := h.ne
  have hs := NeZero.pos (cell K ν)
  have hf := Seed.profile2 (n := 4*cell K ν) (by omega) h.pos h.one h.hk
    (le_trans h.scale (by norm_num))
  obtain ⟨ε₂,h₂,k₂⟩ := uniform h.pos h.radius h.tiny h.two hf
  obtain ⟨ε₃,h₃,k₃⟩ := uniform h.pos h.radius h.tiny h.three
    (Seed.profile3 (Fin 3) (4*cell K ν) h.one)
  refine ⟨min ε₂ ε₃,lt_min h₂ h₃,?_,?_⟩
  · intro t U β ht hu hl hb l hn
    have he := k₂ t U β ht hu (hl.trans_le (min_le_left ..)) hb (plane l) (simple_square l) hn
    simpa only [Fintype.card_bool,target] using he
  intro t U β ht hu hl hb l hn
  have he := k₃ t U β ht hu (hl.trans_le (min_le_right ..)) hb (cube l) (simple_cubic l) hn
  simpa only [Fintype.card_fin,mul_one] using he

end AH.Swarm
