module

public import Pairing.Renewal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Indexing all union gaps by the pins on their left -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable {m : ℕ} (H : ℕ → Prop) (g : ℕ → ℕ)

def clock (m : ℕ) : Bits m := fun i => decide (H i.val)

def segment (i : ℕ) : ℝ := if H i then g (i+1) else 0

def follows (m : ℕ) := ∀ i < m, g i = if H i then 1 else 1+g (i+1)

theorem indexed (he : g m = 0) (hg : follows H g m) :
    run (clock H m) = g 0 ∧
    power (clock H m) = (g 0:ℝ)^2 + ∑ i ∈ range m, (segment H g i)^2 := by
  induction m generalizing H g with
  | zero => simp [run,power,runs,closed,he]
  | succ m ih =>
    let H' := fun i => H (i+1)
    let g' := fun i => g (i+1)
    have hs : follows H' g' m := fun _ hi => hg _ (Nat.succ_lt_succ hi)
    obtain ⟨hr,hp⟩ := ih H' g' he hs
    have hc : tail (clock H (m+1)) = clock H' m := by
      funext i; simp [tail,clock,H']
    have h₀ := hg 0 (Nat.succ_pos _)
    have hr' : run (clock H (m+1)) = g 0 := by
      rw [run,hc,hr,h₀]
      by_cases hh : H 0 <;> simp [clock,g',hh]
    refine ⟨hr',?_⟩
    rw [power,runs,List.map_cons,List.sum_cons,hr',closed,hc,sum_range_succ']
    simp only [power,runs,List.map_cons,List.sum_cons,hr] at hp
    have he' : ∀ i, segment H' g' i = segment H g (i+1) := fun _ => rfl
    simp_rw [he'] at hp
    by_cases hh : H 0
    · have ha : clock H (m+1) 0 = true := by simp [clock,hh]
      have hb : segment H g 0 = g' 0 := by simp [segment,hh,g']
      rw [ha,ite_eq_left rfl,List.map_cons,List.sum_cons,hr,hb]
      linarith only [hp]
    simp [clock,hh,segment] at hp ⊢
    linarith

theorem length_prefix (hg : follows H g m) {k : ℕ} (hk : k ≤ m) :
    ∑ i ∈ range k, segment H g i = (k:ℝ)+g k-g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih (by omega)]
    have he := hg k hk
    by_cases hh : H k <;> simp [segment,hh] at he ⊢ <;> rw [he] <;> push_cast <;> ring

theorem segment_nn (i : ℕ) : 0 ≤ segment H g i := by
  unfold segment; split <;> simp

end AH.Renewal
