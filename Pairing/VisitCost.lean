module

public import Pairing.FreeJump
public import Pairing.StageEnds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Accumulated variation along a stretch of free stages -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Sweep.Beacon

variable {N : ℕ} {A : Fin N → Prop}

theorem steps (f g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i)
    (step : ∀ i j, A i → A j → i.val+1 = j.val → |f j - f i| ≤ g j)
    (hc : ∀ i j k, A i → A k → i ≤ j → j ≤ k → A j)
    (i j : Fin N) (hi : A i) (hj : A j) (hij : i ≤ j) :
    |f j - f i| ≤ ∑ u ∈ univ.filter (fun u => i < u ∧ u ≤ j), g u := by
  generalize hd : j.val-i.val = d
  induction d generalizing j with
  | zero =>
    rw [show j = i from by omega,sub_self,abs_zero]
    exact sum_nonneg fun u _ => hg u
  | succ d ih =>
    let k : Fin N := ⟨i.val+d,by omega⟩
    have hk : k.val = i.val+d := rfl
    have ha := hc i k j hi hj (by omega) (by omega)
    have h₁ := ih k ha (by omega) (by omega)
    have h₂ := step k j ha hj (by omega)
    have he : univ.filter (fun u => i < u ∧ u ≤ j) =
        insert j (univ.filter fun u => i < u ∧ u ≤ k) := by
      ext u
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      omega
    rw [he,sum_insert (by simp only [mem_filter,mem_univ,true_and]; omega)]
    exact (abs_sub_le _ (f k) _).trans (add_le_add h₂ h₁)

theorem variation (f g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i)
    (step : ∀ i j, A i → A j → i.val+1 = j.val → |f j - f i| ≤ g j)
    (hc : ∀ i j k, A i → A k → i ≤ j → j ≤ k → A j)
    (i j : Fin N) (hi : A i) (hj : A j) : |f j - f i| ≤ ∑ u, g u := by
  wlog h : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this j i hj hi (le_of_not_ge h)
  exact (steps f g hg step hc i j hi hj h).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j))

open Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {R : Record X N} {a b v : Fin N}

def spanTime (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] {N : ℕ}
    (a b : Fin N) (s : Stamp N (width X I)) :=
  pinSlot X I a ≤ s ∧ s ≤ tick (width X I) b

local notation "B" => spanTime X I

theorem contains_stamp {s : Stamp N (width X I)}
    (ha : a ≤ v) (hb : v ≤ b) (h : runBand X I v s) : B a b s := by
  refine ⟨le_trans ?_ h.1,h.2.trans ?_⟩
  · rcases ha.eq_or_lt with hv|hv
    · rw [hv]
    exact le_of_lt (stamp_lt.mpr (.inl hv))
  rcases hb.eq_or_lt with hv|hv
  · rw [hv]
  exact le_of_lt (stamp_lt.mpr (.inl hv))

theorem between_stages {s : Stamp N (width X I)}
    (h : B a b s) (hv : pinSlot X I v ≤ s) (hv' : s ≤ tick (width X I) v) :
    a ≤ v ∧ v ≤ b := by
  constructor
  · by_contra! h'
    exact not_lt_of_ge (h.1.trans hv') (stamp_lt.mpr (.inl h'))
  by_contra! h'
  exact not_lt_of_ge (hv.trans h.2) (stamp_lt.mpr (.inl h'))

theorem between_free {s : Stamp N (width X I)}
    (hf : ∀ j, a ≤ j → j ≤ b → R j = none) (h : B a b s) :
    finePins I R s = none := by
  cases hs : finePins I R s with
  | none => rfl
  | some p =>
    obtain ⟨j,rfl,hj⟩ := (fine_some I R).mp hs
    have hb := between_stages (v := j) h le_rfl (band_tick j).1
    rw [hf j hb.1 hb.2] at hj
    contradiction

end AH.Sweep.Beacon
