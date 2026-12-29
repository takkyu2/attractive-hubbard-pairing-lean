module

public import Pairing.SpinAlgebra
public import Pairing.Susceptibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cold-uniform spin current susceptibility -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire

variable {X I : Type} [Fintype X]

def ends (x y : X) (b : Bool) := if b then y else x

omit [Fintype X] in
theorem ends_inj {x y : X} (h : x ≠ y) : Function.Injective (ends x y) := by
  intro a b e
  cases a <;> cases b <;> simp_all [ends]

omit [Fintype X] in
theorem ends_indicator {x y : X} (h : x ≠ y) (z : X) :
    indicator (ends x y) z = pin z x + pin z y := by
  have he : z ∈ Set.range (ends x y) ↔ x = z ∨ y = z := by
    simp [ends,eq_comm]
  simp only [indicator,he,pin]
  split_ifs <;> simp_all

theorem raise_bound (x y : X) : Bound (raising x y) 1 :=
  (c_bound false _).transp.unit_mul (c_bound true _)

variable [Fintype I] [AddCommGroup X] {δ : I → X} {t U μ β D : ℝ} {v : X → ℝ}
  (hδ : Simple δ) (ht : 0 < t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
  (hc : 1024 * Fintype.card I * t ≤ U)
  (hv : ∀ x j, v (near δ x j) - v x ≤ Real.log 2)

include hδ ht hU hμ hβ hc hv

theorem electron_decay {x y : X} (hD : v y - v x ≤ -D)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |(bridge ((-β) • H δ t U μ) (c false y) ((-β) • H δ t U μ) s * (c false x)ᵀ).trace| ≤
      64*Z δ t U μ β * Real.exp (-(D + β*U/8 * min s (1-s))) := by
  have he (u z : X) : indicator (fun _ : Unit => u) z = pin z u := by
    simp [indicator,pin,eq_comm]
  have hq (z : X) : Shift (spin z) (c false x)ᵀ (indicator (fun _ : Unit => x) z) := by
    rw [he]; simpa [sign] using (spin_c z false x).transpose
  have hq' (z : X) : Shift (spin z) (c false y) (-indicator (fun _ : Unit => y) z) := by
    rw [he]; simpa [sign] using spin_c z false y
  have h := imbalance hδ ht hU hμ hβ hc hs (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (c_bound false x).transp (c_bound false y)
    hq hq' hv (fun _ => hD)
  rw [Fintype.card_unit,pow_one,pow_one] at h
  exact h.trans_eq (by ring)

variable {x y z w : X} (hxy : x ≠ y) (hzw : z ≠ w)
  (hD : ∀ a, a = x ∨ a = y → ∀ b, b = z ∨ b = w → v b - v a ≤ -D)
include hxy hzw hD
theorem spin_decay {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |(bridge ((-β) • H δ t U μ) (spinHop z w) ((-β) • H δ t U μ) s * spinHop x y).trace| ≤
      (256*Z δ t U μ β * Real.exp (-2*D)) * Real.exp (-(β*U/4) * min s (1-s)) := by
  have hq (u : X) : Shift (spin u) (raising x y) (indicator (ends x y) u) := by
    rw [ends_indicator hxy]; exact spin_raising u x y
  have hq' (u : X) : Shift (spin u) (raising w z)ᵀ (-indicator (ends w z) u) := by
    rw [ends_indicator hzw.symm]; exact (spin_raising u w z).transpose
  have hd (i : Bool) : v (ends w z i) - v (ends x y i) ≤ -D := by
    cases i
    · exact hD _ (.inl rfl) _ (.inr rfl)
    exact hD _ (.inr rfl) _ (.inl rfl)
  have h := imbalance hδ ht hU hμ hβ hc hs (ends_inj hxy) (ends_inj hzw.symm)
    (raise_bound x y) (raise_bound w z).transp hq hq' hv hd
  rw [Fintype.card_bool,← Real.exp_nat_mul] at h
  rw [spin_ward,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [mul_assoc (256 * _),← Real.exp_add]
  push_cast
  rw [show 2 * -(D + β*U/8 * min s (1-s)) = -2*D + -(β*U/4) * min s (1-s) by ring]
  ring

theorem spin_sus :
    β * |sus ((-β) • H δ t U μ) (spinHop z w) (spinHop x y)| ≤
      2048 * Z δ t U μ β * Real.exp (-2*D) / U := by
  have hz := Z_pos δ t U μ β
  have h := sus_decay _ _ _ (z := 256*Z δ t U μ β * Real.exp (-2*D))
    (a := β*U/4) (by positivity) (by positivity) (fun _ hs =>
    spin_decay hδ ht hU hμ hβ hc hv hxy hzw hD hs)
  apply (mul_le_mul_of_nonneg_left h hβ.le).trans_eq
  field_simp
  ring

end AH.Wire
