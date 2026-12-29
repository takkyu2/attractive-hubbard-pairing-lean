module

public import Pairing.MosaicStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lifts on a periodic axis and transport by bounded steps -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

def Close (r : ℕ) (x y : ZMod L) := ∃ a : ℤ, (a : ZMod L) = y-x ∧ a.natAbs ≤ r

variable {x y z : ZMod L} {r s : ℕ}

theorem Close.refl (x : ZMod L) (r : ℕ) : Close r x x := ⟨0,by simp,by simp⟩

theorem Close.mono (h : Close r x y) (hr : r ≤ s) : Close s x y :=
  let ⟨a,ha,he⟩ := h
  ⟨a,ha,he.trans hr⟩

theorem Close.symm (h : Close r x y) : Close r y x := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨-a,by rw [Int.cast_neg,ha,neg_sub],by simpa using he⟩

theorem Close.chain (h : Close r x y) (h' : Close s y z) : Close (r+s) x z := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := h'
  exact ⟨a+b,by rw [Int.cast_add,ha,hb,add_comm,sub_add_sub_cancel],
    (Int.natAbs_add_le ..).trans (Nat.add_le_add he hf)⟩

theorem Close.shift (x : ZMod L) {a : ℕ} (h : a ≤ r) : Close r x (x+↑a) :=
  ⟨a,by simp,by simpa using h⟩

theorem Close.transport {f : ZMod L → ZMod m}
    (step : ∀ x a, a ≤ w → Close s (f x) (f (x+↑(a:ℕ))))
    (h : Close (r*w) x y) : Close (r*s) (f x) (f y) := by
  have move (x : ZMod L) (a : ℕ) (ha : a ≤ r*w) : Close (r*s) (f x) (f (x+↑a)) := by
    clear h
    induction r generalizing x a with
    | zero =>
      rw [Nat.zero_mul] at ha
      rw [Nat.eq_zero_of_le_zero ha,Nat.cast_zero,add_zero]
      exact Close.refl ..
    | succ r ih =>
      rw [Nat.succ_mul] at ha ⊢
      have hm := (ih x (a-w) (by omega)).chain
        (step (x+↑(a-w)) (min w a) (min_le_left ..))
      rw [add_assoc,← Nat.cast_add,show a-w+min w a = a by omega] at hm
      exact hm
  obtain ⟨a,ha,he⟩ := h
  rcases le_total 0 a with h₁|h₁
  · have hx : x + (a.natAbs : ZMod L) = y := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h₁,ha,add_sub_cancel]
    exact hx ▸ move x _ he
  have hy : y + (a.natAbs : ZMod L) = x := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h₁,Int.cast_neg,ha,
      neg_sub,add_sub_cancel]
  have hh := (move y _ he).symm
  rwa [hy] at hh

end AH.Mosaic
