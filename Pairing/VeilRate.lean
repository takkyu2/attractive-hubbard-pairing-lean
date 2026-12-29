module

public import Pairing.VeilSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting possible names in a ball from a per-cell cap -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable [Fintype C] {I : Type} [Fintype I] {b N : ℕ}

theorem people (h : Growth d b) (loc : I → C)
    (hN : ∀ c, (univ.filter fun i => loc i = c).card ≤ N) (x : C) (r : ℕ) :
    (univ.filter fun i => d (loc i) x ≤ r).card ≤ b*(2*r+1)^4*N := by
  have he : (univ.filter fun i => d (loc i) x ≤ r) ⊆
      (diskAt d x r).biUnion fun c => univ.filter fun i => loc i = c := by
    intro i hi
    exact mem_biUnion.mpr ⟨loc i,mem_diskAt.mpr (mem_filter.mp hi).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ((sum_le_sum fun c _ => hN c).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h _ _)

def rate (b N : ℕ) := (b+1)*5^4*(N+1)

theorem bounds (b N r : ℕ) : b*(2*(2*r)+1)^4*N ≤ rate b N ^ (r+1) := by
  have hw : 2*(2*r)+1 ≤ 5^(r+1) := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ _ (r+1)]
      omega
  have he (m : ℕ) : m ≤ (m+1)^(r+1) :=
    (Nat.le_succ _).trans (le_self_pow₀ (by omega) (by omega))
  rw [rate,mul_pow,mul_pow,← pow_mul (5:ℕ),Nat.mul_comm 4,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (he b) (Nat.pow_le_pow_left hw 4)) (he N)

end AH.Veil
