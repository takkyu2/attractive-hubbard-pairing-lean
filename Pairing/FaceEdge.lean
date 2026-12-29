module

public import Pairing.FacePenalty
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # A test at the incoming face of an arbitrary cyclic interval -/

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
local notation "j₃" => (Fintype.card J:ℝ)

theorem incoming (h : 0 < b.len) : live b.indices (b.cut 0) := by
  right
  rw [show b.cut 0+1 = b.slot 0 by simp [Bin.cut,Bin.slot]]
  exact b.slot_mem h

theorem border_two (b : Bin n) : (border b.indices).card ≤ 2 := by
  have hs : border b.indices ⊆ {b.cut 0,b.slot b.len} := by
    intro i hi
    obtain ⟨hi,h₀⟩ := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton]
    rcases h₀ with (h|h)|(h|h)
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      have ht := mem_range.mp hj
      have hx : i = b.slot (j+1) := by
        rw [show b.slot (j+1) = b.slot j + 1 by rw [Bin.slot,Bin.slot,Bin.cut,Bin.cut,Nat.cast_succ (j+1),add_assoc],he,sub_add_cancel]
      have hh : j+1 = b.len := by
        by_contra hh
        exact hi (hx.symm ▸ b.slot_mem (by omega : j+1 < b.len))
      exact Or.inr (hh ▸ hx)
    · exact (hi (by simpa using h)).elim
    · exact (hi h).elim
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have ht := mem_range.mp hj
    have hx : b.cut j = i := by rw [← b.pred,he,add_sub_cancel_right]
    rcases j with _|j
    · exact Or.inl hx.symm
    exact (hi (hx ▸ b.slot_mem (by omega : j < b.len))).elim
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

def flagged (b : Bin n) (Q : Bits J → Prop) (R : Tape n J) : ℝ :=
  if ∃ x, stamps b R x ∧ Q x then 1 else 0

theorem flagged_nn (b : Bin n) (R : Tape n J) : 0 ≤ flagged b Q R := by
  unfold flagged; split <;> simp

theorem flagged_le (b : Bin n) (R : Tape n J) : flagged b Q R ≤ 1 := by
  unfold flagged; split <;> simp

omit [Fintype X] [Fintype I] in
theorem marked {P : Bits J → Prop} (hu : 0 < u)
    (hp : ∀ x y, Q x → ¬ P y → u*j₃ ≤ ((misses x y).card:ℝ))
    (h : legal e δ b.indices z R) (hn : duplex (fun y => ¬ P y) (z (b.cut 0))) :
    flagged b Q R ≤ Real.exp (-(30*j₃)) * jumpFactor u ^ number b.indices z := by
  unfold flagged
  split
  · rename_i hx
    obtain ⟨x,hx,hq⟩ := hx
    apply enough hu _ ((hp x _ hq hn.1).trans ?_)
    exact_mod_cast discrepancies h hx
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)

end AH.Census.Face
