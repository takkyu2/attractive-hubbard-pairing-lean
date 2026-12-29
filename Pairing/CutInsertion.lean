module

public import Pairing.UniformSpread
public import Pairing.Rms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous two-time estimate with a central contraction -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Supply
open GibbsTrace

variable {X I : Type} [Fintype X] {k : ℕ}


section
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]

def middle (T : SqR ι) (β s : ℝ) (B A C : SqR ι) :=
  (thermal T (β-s) * Aᵀ * (thermal T (s/2) * B * thermal T (s/2)) * C).trace / total T β

theorem middle_sum (T : SqR ι) (β s : ℝ) (B : SqR ι) (p : α → ℝ) (f : α → SqR ι) :
    middle T β s B (meanOp p f) (meanOp p f) =
      ∑ i, p i * ∑ j, p j * middle T β s B (f i) (f j) := by
  simp only [middle,trace_bilinear,Finset.sum_div,mul_div_assoc]

theorem middle_le [Nonempty ι] {T B : SqR ι} (ht : T.IsSymm) (hb : Bound B 1)
    (β s : ℝ) (A : SqR ι) : middle T β s B A A ≤ twoTime T β Aᵀ A s := by
  have h := ev_sandwich ht (β-s) hb (thermal T (s/2) * A)
  rw [one_mul,ev_eq,ev_eq,div_le_div_iff_of_pos_right (total_pos ht.eq _),
    transpose_mul,thermal_symm ht.eq] at h
  rw [middle,twoTime,div_le_div_iff_of_pos_right (total_pos ht.eq _)]
  have hh := thermal_add ht.eq (s/2) (s/2)
  rw [add_halves] at hh
  rw [hh]
  simp only [mul_assoc] at h ⊢
  exact h

end

variable [AddCommGroup X] [Fintype I] {δ : I → X} {p : Fin k → X → ℝ}
  {t U μ β s r : ℝ} {B : Single X}

def marked (δ : I → X) (t U μ β s : ℝ) (B : Single X) (x y : Fin k → X) :=
  middle (H δ t U μ) β s (B ⊗ₖ B) (source x) (source y)

theorem marked_nn (hU : 0 ≤ U) (hs : s ∈ Set.Icc 0 β)
    (B : Single X) (x y : Fin k → X) : 0 ≤ marked δ t U μ β s B x y := by
  have h := (heat_RP δ t U μ (β-s) hU (sub_nonneg.mpr hs.2)).insert (removeAll x)ᵀ
  have h₁ := RP.heat_mul δ t U μ (s/2) h hU (div_nonneg hs.1 (by norm_num))
  have h₂ := RP.heat_mul δ t U μ (s/2) (h₁.insert B) hU (div_nonneg hs.1 (by norm_num)) (removeAll y)
  rw [marked,middle,source,source,kron_t,← mul_assoc _ _ (thermal _ (s/2)),
    ← mul_assoc _ (thermal _ (s/2))]
  exact div_nonneg h₂ (Z_pos ..).le

theorem marked_one (x y : Fin k → X) :
    marked δ t U μ β s 1 x y = bridge δ t U μ β s x y := by
  rw [marked,middle,one_kronecker_one,mul_one,← thermal_add (H_symm ..).eq,
    add_halves,bridge,twoTime]

theorem marked_price (hU : 0 ≤ U) (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (hr : 0 < r) (he : Sparse p (H δ t U μ) β r) (hs : s ∈ Set.Icc 0 (β/2))
    (hb : Bound B 1) {F : (Fin k → X) → (Fin k → X) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, F x y ≤ L * law p x * law p y) :
    ∑ x, ∑ y, F x y * marked δ t U μ β s B x y ≤ L * (2*r^k) := by
  have h := diffuse_bound (H_symm δ t U μ) hp hm hr he hs
  rw [← mean_readout] at h
  have hh := (middle_le (H_symm ..) (hb.tensor hb) ..).trans h
  rw [middle_sum] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hL)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x y) (marked_nn hU
    ⟨hs.1,by linarith only [hs.1,hs.2]⟩ ..)

end AH.Supply
