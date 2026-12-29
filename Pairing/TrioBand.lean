module

public import Pairing.TrioRibbon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cap, floor and duration budget for all static bins taken together -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices
local notation "N₇" => side n

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}

def reserved := univ.biUnion fun y : Fin p × Bool => (F.bins (y.1,some y.2)).indices

local notation "𝓟₇" => F.reserved

theorem reserved_in (i : Fin p) (t : Bool) :
    (F.bins (i,some t)).indices ⊆ 𝓟₇ :=
  fun _ h => mem_biUnion.mpr ⟨(i,t),mem_univ _,h⟩

theorem static_size : (𝓟₇).card ≤ p*2*(2*F.edge) := by
  refine card_biUnion_le.trans ?_
  simp only [Bin.size]
  change ∑ _ : Fin p × Bool, 2*F.edge ≤ _
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,smul_eq_mul]
  exact le_rfl

theorem bin_time (x : Slot p) (τ : ℝ) :
    duration (F.bins x).indices τ = (F.extent x.2:ℝ)*(dt N₇*τ) := by
  rw [duration,Bin.size,mul_assoc]; rfl

theorem full_time (τ : ℝ) :
    duration 𝓢₇ τ = ((p*F.period:ℕ):ℝ)*(dt N₇*τ) := by
  rw [duration,Bin.size,mul_assoc]; rfl

theorem static_time (hτ : 0 ≤ τ) (hr : r^2*((p:ℝ)*2*(2*F.edge)*(dt N₇*τ)) ≤ 1) :
    r^2 * duration (𝓢₇ ∩ 𝓟₇) τ ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)) hr
  rw [duration,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold dt; positivity)
  exact_mod_cast (card_le_card (inter_subset_right (s₁ := 𝓢₇) (s₂ := 𝓟₇))).trans F.static_size

theorem band (hτ : 0 ≤ τ) (hr : 0 ≤ r) (h : ((p*F.period:ℕ):ℝ)*(dt N₇*τ) ≤ E)
    (hl : D ≤ 2*F.edge*(dt N₇*τ)) (hc : r*(2*F.core*(dt N₇*τ)) ≤ 2*E) :
    Band 𝓢₇ (fun _ : Unit => 𝓓₇) τ E D r := by
  refine ⟨Census.Face.border_two F.full,(F.full_time τ).trans_le h,fun _ => F.layout,?_,?_⟩
  · intro _ b
    rw [F.bin_time]
    exact hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (F.length_bound b).1)
      (by unfold dt; positivity))
  intro _ b
  rw [F.bin_time]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) hc
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (F.length_bound b).2)
    (by unfold dt; positivity)

theorem slots_count (p : ℕ) : Fintype.card (Slot p) = p*3 := by
  simp [Slot]

end AH.Census.Group.Trio
