module

public import Pairing.Reflection
public import Pairing.ThermalMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A simultaneous family of pair endpoints in one clock record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Supply
open GibbsTrace

variable {X I : Type} [Fintype X] {k : ℕ}


def removeAll (x : Fin k → X) : Single X := (List.ofFn (fun i => f (x i))).reverse.prod

def allowed : {k : ℕ} → (Fin k → X) → Bits X → ℝ
  | 0, _, _ => 1
  | _+1, x, a => if a (x 0) then allowed (fun i => x i.succ) (flip (x 0) a) else 0

theorem remove_square (x : Fin k → X) :
    (removeAll x)ᵀ * removeAll x = diagonal (allowed x) := by
  induction k with
  | zero =>
    simp [removeAll,show allowed x = fun _ => 1 by funext; rw [allowed]]
  | succ k ih =>
    let y (i : Fin k) := x i.succ
    have h : removeAll x = removeAll y * f (x 0) := by
      simp only [removeAll,List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton,y]
    rw [h,transpose_mul,← mul_assoc, mul_assoc (f (x 0))ᵀ,ih]
    ext a d
    rw [mul_assoc,ft_row,diagonal_mul,f_entry,flip_at,phase_self,flip_twice,diagonal_apply,allowed]
    cases e : a (x 0) <;> by_cases u : a = d <;> simp [u,y,← mul_assoc,mul_right_comm]

def bit (a : Bits X) (x : X) : ℝ := if a x then 1 else 0

omit [Fintype X] in
theorem bit_nn (a : Bits X) (x : X) : 0 ≤ bit a x := by unfold bit; split <;> simp

omit [Fintype X] in
theorem allowed_le (x : Fin k → X) (a : Bits X) :
    0 ≤ allowed x a ∧ allowed x a ≤ ∏ i, bit a (x i) := by
  induction k generalizing a with
  | zero => simp [allowed]
  | succ k ih =>
    rw [allowed,Fin.prod_univ_succ]
    cases h : a (x 0) with
    | false => simp [bit,h]
    | true =>
      rw [ite_eq_left rfl,show bit a (x 0) = 1 by simp [bit,h],one_mul]
      obtain ⟨hn,hh⟩ := ih (fun i => x i.succ) (flip (x 0) a)
      refine ⟨hn,hh.trans (prod_le_prod₀ (fun i _ => bit_nn ..) ?_)⟩
      intro i _
      by_cases e : x i.succ = x 0
      · simp [bit,e,h]
      simp only [bit,flip_off _ e,le_refl]

def source (x : Fin k → X) : Op X := removeAll x ⊗ₖ removeAll x

def occupancy (x : Fin k → X) (a : Fock X) := allowed x a.1 * allowed x a.2

theorem source_square (x : Fin k → X) :
    (source x)ᵀ * source x = diagonal (occupancy x) := by
  rw [source,kron_t,← mul_kronecker_mul,remove_square]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [kronecker_apply,diagonal_apply,Prod.mk.injEq,occupancy]
  by_cases h : a = c <;> by_cases u : b = d <;> simp [h,u]

omit [Fintype X] in
theorem occupancy_le (x : Fin k → X) (a : Fock X) :
    0 ≤ occupancy x a ∧ occupancy x a ≤ ∏ i, bit a.1 (x i) := by
  obtain ⟨h,h'⟩ := allowed_le x a.1
  obtain ⟨g,g'⟩ := allowed_le x a.2
  refine ⟨mul_nonneg h g, (mul_le_of_le_one_right h (g'.trans ?_)).trans h'⟩
  exact prod_le_one₀ (fun _ _ => bit_nn ..) (fun _ _ => by unfold bit; split <;> simp)

variable [AddCommGroup X] [Fintype I]

def bridge (δ : I → X) (t U μ β s : ℝ) (x y : Fin k → X) :=
  twoTime (H δ t U μ) β (source x)ᵀ (source y) s

theorem bridge_nn (δ : I → X) (t U μ β s : ℝ) (hU : 0 ≤ U) (hs : s ∈ Set.Icc 0 β)
    (x y : Fin k → X) : 0 ≤ bridge δ t U μ β s x y := by
  have h := (heat_RP δ t U μ (β-s) hU (sub_nonneg.mpr hs.2)).insert (removeAll x)ᵀ
  have h' := RP.heat_mul δ t U μ s h hU hs.1 (removeAll y)
  rw [bridge,twoTime,source,source,kron_t]
  exact div_nonneg h' (Z_pos ..).le

end AH.Supply
