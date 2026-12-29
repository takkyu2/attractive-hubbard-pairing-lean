module

public import Pairing.FaceJoint
public import Pairing.PhysicalCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common physical window for all readings of the recorded spans -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}

open Spectral Swarm
variable {L w : ℕ} [NeZero w] (g : Grid δ L) {A : Finset X}
    {ρ : ℝ} (hw : 4*w ≤ L) (hA : Swarm.Separate g w A)

variable {K ν : ℝ}

def tolerance (d ρ : ℝ) := (2048*d^2*jumpFactor (ρ/10^20))⁻¹

theorem tolerance_pos {d : ℝ} (h : 0 < d) (ρ : ℝ) : 0 < tolerance d ρ := by
  unfold tolerance jumpFactor
  positivity

theorem afford {d : ℝ} (h : 0 < d) (hU : 0 < U) (hh : t/U < tolerance d ρ) :
    2048*d^2*jumpFactor (ρ/10^20)*t ≤ U := by
  have he := (div_lt_iff₀ hU).mp hh
  apply (mul_le_mul_of_nonneg_left he.le (by unfold jumpFactor; positivity)).trans_eq
  rw [← mul_assoc,tolerance,mul_inv_cancel₀ (by unfold jumpFactor; positivity),one_mul]

local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "ρ₂" => target K ν

theorem physical (h : Small K ν) :
    let _ := h.ne
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      10^24 ≤ ν*(β*scale t U) → ∀ l : ℕ, 4*w₄ ≤ side l →
      ∀ᶠ N in atTop,
      (∀ i, readings (plane l) w₄ t U (chem 2 t U ν) β ρ₂ i N) ∧
      (∀ i, readings (Spectral.cube l) w₄ t U (chem 3 t U ν) β ν i N) := by
  let _ := h.ne
  obtain ⟨ε,hε,h₂,h₃⟩ := Swarm.physical h
  refine ⟨min ε (min (tolerance 2 ρ₂) (tolerance 3 ν)),
    lt_min hε (lt_min (tolerance_pos (by norm_num) _) (tolerance_pos (by norm_num) _)),?_⟩
  intro t U β ht hU hs hb l hl
  rw [lt_min_iff,lt_min_iff] at hs
  have hj : 0 < scale t U := by unfold scale; positivity
  have hβ : 0 < β := pos_of_mul_pos_left
    (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 10^24).trans_le hb) h.pos.le) hj.le
  have hc (d : ℕ) (hd : 1 ≤ (d:ℝ)) : chem d t U ν ≤ -U/2 := by
    unfold chem
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd,h.one]) hj.le) (by norm_num))
  have hr : 0 < ρ₂ := mul_pos h.pos (zero_lt_one.trans_le (one_le_logCell h.hk h.pos h.one))
  have hr' : ρ₂ ≤ 1 := by unfold target; linarith only [h.sparse]
  apply Filter.Eventually.and <;> rw [Filter.eventually_all] <;> intro i
  · apply joint _ i (simple_square l) ht hU (hc 2 (by norm_num)) hβ hr hr' _
      (h₂ t U β ht hU hs.1 hb l hl)
    rw [Fintype.card_bool]
    push_cast
    exact afford (by norm_num) hU hs.2.1
  apply joint _ i (simple_cubic l) ht hU (hc 3 (by norm_num)) hβ h.pos h.one _
    (h₃ t U β ht hU hs.1 hb l hl)
  rw [Fintype.card_fin]
  push_cast
  exact afford (by norm_num) hU hs.2.2

end AH.Census.Face
