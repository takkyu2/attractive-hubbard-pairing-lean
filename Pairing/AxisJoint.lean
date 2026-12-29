module

public import Pairing.AxisResponse
public import Pairing.AxisSupply
public import Pairing.OrderJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform axis and hopping thresholds for the two winding estimates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

def factor (K ν : ℝ) := 128*(cell K ν:ℝ)

theorem Small.factor_pos (h : Small K ν) : 0 < factor K ν :=
  mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num)
    (cell_four h.base h.pos (by linarith only [h.tiny])))

def Net (K ν : ℝ) (F : ℝ → ℝ → ℝ → ℕ → Prop) :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t U : ℝ, 0 < t → 0 < U → t/U < ε →
    ∀ᶠ l in atTop, ∀ β : ℝ, winter K ≤ ν*(β*scale t U) → F t U β l

theorem Net.all {A : Type} [Fintype A] {F : A → ℝ → ℝ → ℝ → ℕ → Prop}
    (h : ∀ i, Net K ν (F i)) : Net K ν (fun t U β l => ∀ i, F i t U β l) := by
  unfold Net at *
  filter_upwards [eventually_all.mpr h] with ε hε t U ht hu hx
  filter_upwards [eventually_all.mpr (fun i => hε i t U ht hu hx)] with l hl β hw i
  exact hl i β hw

theorem Net.both {F G : ℝ → ℝ → ℝ → ℕ → Prop} (h : Net K ν F) (g : Net K ν G) :
    Net K ν (fun t U β l => F t U β l ∧ G t U β l) := by
  unfold Net at *
  filter_upwards [h,g] with ε hε gε t U ht hu hx
  filter_upwards [hε t U ht hu hx,gε t U ht hu hx] with l hl gl β hw
  exact ⟨hl β hw,gl β hw⟩

theorem Realized.net {F : ℝ → ℝ → ℝ → ℕ → Prop} (h : Realized K ν F) :
    Net K ν F := by
  obtain ⟨e,N,he,hh⟩ := h
  filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds he)] with ε hε t U ht hu hx
  filter_upwards [eventually_ge_atTop N] with l hl β hw
  exact hh t U β ht hu (hx.trans_le hε) hw l hl

def margin (b t U β : ℝ) (d l : ℕ) :=
  Torque.gain b β - 65536*scale t U*(side l:ℝ)^d*(1/2:ℝ)^(side l)

def Turn3 (K ν : ℝ) (i : Fin 3) (t U β : ℝ) (l : ℕ) :=
  margin (factor K ν) t U β 3 l ≤ stiffness (AH.cubic l) t U (chem 3 t U ν) β i (side l) ∧
    stiffness (AH.cubic l) t U (chem 3 t U ν) β i (side l) ≤ 160000000*scale t U*ν

def Turn2 (K ν : ℝ) (i : Bool) (t U β : ℝ) (l : ℕ) :=
  margin 1 t U β 2 l ≤ stiffness (square l) t U (chem 2 t U ν) β i (side l) ∧
    stiffness (square l) t U (chem 2 t U ν) β i (side l) ≤ 110000000*scale t U*target K ν

theorem price_le : Veil.planar ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

end AH.Ordered
