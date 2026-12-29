module

public import Pairing.Beacon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The minimum of the column cones distinguishes all the nominated pairs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Wick Records Wire Wire.Many Fiber

variable {X I Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n k : ℕ}
  {a b : ℝ} {x : Ω → X} {d : Ω → Ω → ℕ}

variable {S : Ω → Finset (Fin (side n))}

omit [Fintype X] [Fintype I] in
theorem min_smooth [NeZero k] {p : Fin k → Node n X → ℝ}
    (hp : ∀ j, Smooth δ (p j) a b) :
    Smooth δ (fun u => univ.inf' univ_nonempty (fun j => p j u)) a b := by
  let f (u : Node n X) := univ.inf' univ_nonempty (fun j => p j u)
  have he (u v : Node n X) (c : ℝ) (h : ∀ j, p j u - p j v ≤ c) :
      f u - f v ≤ c := by
    rw [sub_le_comm]
    exact le_inf' _ _ fun j _ => sub_le_comm.mp
      (le_trans (sub_le_sub_right (inf'_le (fun i => p i u) (mem_univ j)) _) (h j))
  refine ⟨fun u z => abs_le.mpr ⟨?_,he _ _ _ fun j => (abs_le.mp ((hp j).clock u z)).2⟩,
    fun u z l => he _ _ _ fun j => (hp j).spatial u z l⟩
  have hx := he (u,z) (u+1,z) (a/2) (fun j => (abs_le.mp
    (by rw [abs_sub_comm]; exact (hp j).clock u z : |p j (u,z) - p j (u+1,z)| ≤ a/2)).2)
  change -(a/2) ≤ f (u+1,z) - f (u,z)
  linarith only [hx]

def fall (b : ℝ) (l : ℕ) := b^32/(b^16)^l

theorem fall_exp (hb : 0 < b) (l : ℕ) :
    Real.exp (16*Real.log b - (16*Real.log b*l - 16*Real.log b)) = fall b l := by
  rw [show 16*Real.log b - (16*Real.log b*l - 16*Real.log b) =
    (32:ℕ)*Real.log b - (l:ℝ)*((16:ℕ)*Real.log b) by push_cast; ring,
    Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hb]
  rfl

omit [Fintype X] [Fintype I] in
theorem Layout.viable [NeZero k] (g : Layout δ x d S a U β b) (hb : 1 ≤ b)
    {v w : Fin k → Ω} (hd : ∀ j l, d (v j) (w j) ≤ d (v j) (w l)) :
    Sweep.viable δ U β (b^16) (chooseTime S a v) (chooseTime S a w)
      (x ∘ v) (x ∘ w) (∏ j, fall b (d (v j) (w j))) := by
  intro r s hs
  have hu := left_ne_zero_of_mul hs
  have ht := right_ne_zero_of_mul hs
  let p (j : Fin k) := (g.cone (w j)).choose
  have hp (j) := (g.cone (w j)).choose_spec
  refine ⟨_,min_smooth (p := p) (fun j => (hp j).1),?_⟩
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
  rw [← fall_exp (zero_lt_one.trans_le hb)]
  apply Real.exp_le_exp.mpr
  refine sub_le_sub ((inf'_le _ (mem_univ j)).trans ((hp j).2.1 _ (support ht j))) ?_
  refine le_inf' _ _ fun l _ => ?_
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd j l))
    (mul_nonneg (by norm_num) (Real.log_nonneg hb))) _) ((hp l).2.2 _ _ (support hu j))

end AH.Sweep.Beacon
