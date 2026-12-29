module

public import Pairing.MistLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Room for every permissible earlier witness inside a request -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

def grade (j : ℕ) := 8+13*j
def rim (j : ℕ) := 3*2^grade j

theorem rim_le (j : ℕ) : rim j + 2^grade j = reach j := by
  unfold rim reach grade
  rw [show 10+13*j = 8+13*j+2 by omega,pow_add 2 (8+13*j) 2]
  omega

theorem rim_small (j : ℕ) : rim j ≤ horizon j :=
  (Nat.le_add_right _ _).trans ((rim_le _).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega : 10+13*j ≤ 22+13*j)))

theorem into_rim (hi : i ≤ j) : horizon j + rim i ≤ rim (j+1) := by
  have he : 2^grade i ≤ 2^grade j :=
    Nat.pow_le_pow_right (by decide) (by unfold grade; omega)
  unfold rim at *
  rw [show grade (j+1) = grade j + 13 by unfold grade; omega,pow_add,horizon,
    show 22+13*j = grade j + 14 by unfold grade; omega,pow_add]
  omega

theorem rim_fits (hi : i ≤ grade j) (hy : y ∈ disk x (rim j)) : fits x (reach j) (i,y) :=
  (Nat.add_le_add (mem_disk.mp hy) (Nat.pow_le_pow_right (by decide) hi)).trans_eq (rim_le j)

theorem rim_cost (j : ℕ) (x : Site n) :
    ((disk x (rim j)).card:ℝ) * (2*tax 1000 j) ≤ fine j := by
  have hh : (disk x (rim j)).card ≤ 2^(48+26*j) := by
    apply (disk_card x _).trans
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (rim_small j)) _) _).trans (square_size j)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh : ((disk x (rim j)).card:ℝ) ≤ 2^(48+26*j))
    (mul_nonneg (by norm_num) (tax_pos ..).le)).trans (tax_tiny j)

end AH.Risk
