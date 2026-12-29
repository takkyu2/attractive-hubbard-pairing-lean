module

public import Pairing.GateDraw
public import Pairing.VeilGrouped
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the mesh and paying for all possible ordered pairs inside a ball -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Gate
open Cubic.RayPath
variable {R I : Type} {m : ℕ} [NeZero m] {x : ℝ} {i j : Fin m}

variable [DecidableEq R] [Fintype R]
  {U : Spot C → Finset R} {site : R → C} {b : ℝ}

omit [NeZero m] [Fintype R] [DecidableEq R]

theorem mesh (hp : 0 < p) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 1 ≤ p^k * m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (p^k)⁻¹
  exact ⟨m,by exact_mod_cast (show 0 < (m:ℝ) from lt_trans (by positivity) hm),
    (inv_le_iff_one_le_mul₀ (by positivity : 0 < p^k)).mp hm.le |>.trans_eq (mul_comm ..)⟩

theorem finer (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : 1 ≤ q^k * m) (hs : s.1 < k) :
    1 ≤ q^rad s * m :=
  hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq' hs) (by positivity))

theorem price (hb : 0 ≤ b) (hq : 0 ≤ q) (hp : 3*b*q ≤ p)
    (hs : ((U s).card:ℝ) ≤ b ^ rad s) : ∑ _ ∈ U s, 3*q^rad s ≤ p ^ rad s := by
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  have hh : 3 ≤ (3:ℝ)^rad s := le_self_pow₀ (by norm_num) (by unfold rad; omega)
  refine (mul_le_mul hh (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ q^rad s))
    (by positivity) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow,← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) hp _

end Gate
end AH.Veil
