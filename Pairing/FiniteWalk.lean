module

public import Pairing.SweepPositions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Variation on a finite interval with a prescribed step bound -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep

variable {m : ℕ} {A : Fin m → Prop} {C : ℝ}

structure Short (A : Fin m → Prop) (d : ℕ) : Prop where
  convex : ∀ i j k, A i → A k → i ≤ j → j ≤ k → A j
  size : ∀ i k, A i → A k → k.val ≤ i.val + d

theorem walk {f : Fin m → ℝ}
    (step : ∀ i j, A i → A j → i.val+1 = j.val → |f i - f j| ≤ C)
    (hc : ∀ i j k, A i → A k → i ≤ j → j ≤ k → A j)
    (i j : Fin m) (hi : A i) (hj : A j) (hij : i ≤ j) :
    |f i - f j| ≤ ((j.val-i.val : ℕ) : ℝ) * C := by
  generalize hd : j.val-i.val = d
  induction d generalizing j with
  | zero =>
    rw [show j = i from by omega]
    simp
  | succ d ih =>
    let k : Fin m := ⟨i.val+d,by omega⟩
    have hk : k.val = i.val+d := rfl
    have ha := hc i k j hi hj (by omega) (by omega)
    have h₁ := ih k ha (by omega) (by omega)
    have h₂ := step k j ha hj (by omega)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (f k) _).trans (add_le_add h₁ h₂)

theorem Short.bound {d : ℕ} (h : Short A d) {f : Fin m → ℝ} (hc : 0 ≤ C)
    (step : ∀ i j, A i → A j → i.val+1 = j.val → |f i - f j| ≤ C)
    (i j : Fin m) (hi : A i) (hj : A j) :
    |f i - f j| ≤ (d:ℝ)*C := by
  wlog h' : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this j i hj hi (le_of_not_ge h')
  exact (walk step h.convex i j hi hj h').trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr (h.size i j hi hj))) hc)

end AH.Sweep
