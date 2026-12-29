module

public import Pairing.Pressure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the comparison semigroups

All order comparisons in this file are entrywise, including the
off-diagonal condition on a generator.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace AH

def Entries {ι κ : Type} (A : Matrix ι κ ℝ) := ∀ i j, 0 ≤ A i j
def Metzler {ι : Type} (A : Matrix ι ι ℝ) := ∀ i j, i ≠ j → 0 ≤ A i j

namespace Entries
variable {ι κ ν : Type} {A B : Matrix ι κ ℝ}

theorem add (ha : Entries A) (hb : Entries B) : Entries (A+B) :=
  fun i j => add_nonneg (ha i j) (hb i j)

theorem smul {r : ℝ} (ha : Entries A) (hr : 0 ≤ r) : Entries (r • A) :=
  fun i j => mul_nonneg hr (ha i j)

theorem t (ha : Entries A) : Entries Aᵀ := fun i j => ha j i

theorem sum {α : Type} {f : α → Matrix ι κ ℝ} (s : Finset α) (h : ∀ a ∈ s, Entries (f a)) :
    Entries (∑ i ∈ s, f i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_nonneg fun a ha => h a ha i j

theorem mul [Fintype κ] {C : Matrix κ ν ℝ} (ha : Entries A) (hc : Entries C) : Entries (A*C) :=
  fun i j => sum_nonneg fun k _ => mul_nonneg (ha i k) (hc k j)

theorem trace [Fintype ι] {T : Matrix ι ι ℝ} (h : Entries T) : 0 ≤ T.trace :=
  sum_nonneg fun i _ => h i i

theorem one (ι : Type) [DecidableEq ι] : Entries (1 : Matrix ι ι ℝ) := by
  intro i j; rw [Matrix.one_apply]; split <;> simp

theorem pow [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (h : Entries T) (n : ℕ) :
    Entries (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Entries

namespace Metzler
variable {ι : Type} {A B : Matrix ι ι ℝ}

theorem smul {r : ℝ} (ha : Metzler A) (hr : 0 ≤ r) : Metzler (r • A) :=
  fun i j h => mul_nonneg hr (ha i j h)

theorem add (ha : Metzler A) (hb : Metzler B) : Metzler (A+B) :=
  fun i j h => add_nonneg (ha i j h) (hb i j h)

theorem of_entries (ha : Entries A) : Metzler A := fun i j _ => ha i j

theorem of_diag (ha : ∀ i j, i ≠ j → A i j = 0) : Metzler A :=
  fun i j h => (ha i j h).ge

theorem sub_diag (ha : Metzler A) (hb : ∀ i j, i ≠ j → B i j = 0) : Metzler (A-B) := by
  intro i j h
  rw [Matrix.sub_apply,hb i j h,sub_zero]
  exact ha i j h

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem exp_entries (ha : Metzler A) : Entries (exp A) := by
  let f (s : ℝ) := 1 + s • A
  have he : HasDerivAt f A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add (1 : Matrix ι ι ℝ)
  have h₀ : f 0 = 1 := by simp [f]
  have ht := product_limit he h₀
  have hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ 1 + dt n * A i i := by
    apply eventually_all.mpr
    intro i
    have hc := (tendsto_const_nhds (x := (1:ℝ))).add
      (dt_pos.mono_right nhdsWithin_le_nhds |>.mul_const (A i i))
    exact (hc.eventually_const_lt (show 0 < 1 + (0:ℝ)*A i i by simp)).mono fun _ h => h.le
  intro i j
  apply ge_of_tendsto (((continuous_apply j).comp (continuous_apply i)).tendsto _ |>.comp ht)
  filter_upwards [hd] with n hn
  have hp : Entries (f (dt n)) := by
    intro k l
    simp only [f,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h : k = l
    · subst l; rw [ite_eq_left rfl]; exact hn k
    rw [ite_eq_right h,zero_add]
    exact mul_nonneg (by unfold dt; positivity) (ha k l h)
  exact hp.pow n i j

end Metzler
end AH
