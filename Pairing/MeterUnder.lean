module

public import Pairing.MeterPad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pass access estimates to the actual perimeter contacts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}

omit [Fintype Ω] in
theorem Pad.dominated {p : σ → ℝ} (h : Pad f X B) (hv : ∀ i, 0 ≤ p i)
    (hk : ∀ i, p i ≤ X i (f i)) : Controls (massAt f p) X := by
  intro i z
  rw [abs_of_nonneg ((massAt_nn (f := f) hv).pos _ _),massAt,Matrix.of_apply]
  split
  · subst z
    exact hk i
  exact h.nn.pos _ _

omit [Fintype Ω] in
theorem Pad.smaller (h : Pad f X B) (hn : Controls Z Z) (hz : Controls Z X) :
    Pad f Z B := by
  refine ⟨h.cost,hn,fun i z he => h.atSite i z ?_,fun z => le_trans
    (sum_le_sum fun i _ => (le_abs_self _).trans (hz i z)) (h.bill z)⟩
  exact ((abs_pos.mpr he).trans_le (hz i z)).ne'

omit [Fintype Ω] in
theorem Pad.test {P R : Matrix σ Ω ℝ} {G : SqR σ}
    (hp : Controls X P) (hr : Controls Y R) (hg : Controls G G) (hh : 0 ≤ H)
    (hw : Controls W W)
    (he : ∀ x y i j, X i x ≠ 0 → Y j y ≠ 0 → (Pᵀ * G * R) x y ≤ H * W x y) :
    Controls (Xᵀ * G * Y) (H • W) := by
  intro x y
  by_cases h : ∃ i j, X i x ≠ 0 ∧ Y j y ≠ 0
  · obtain ⟨i,j,hi,hj⟩ := h
    have hu : Controls Xᵀ Pᵀ := fun _ _ => hp _ _
    exact (((hu.mul hg).mul hr) x y).trans (he x y i j hi hj)
  have hu : (Xᵀ * G * Y) x y = (Xᵀ * (0 : SqR σ) * Y) x y :=
    Pad.replace _ _ _ _ fun i j hi hj => False.elim (h ⟨i,j,hi,hj⟩)
  rw [hu,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,abs_zero]
  exact mul_nonneg hh (hw.pos x y)

omit [Fintype Ω] in
theorem Tagged.dominated {s : Finset Ω} (h : Tagged M r c f (Subtype.val : s → Ω)
    (fun z i => X i z.val)) (hx : Pad f X B) :
    Controls (massAt f (exposure M r c)) X ∧
      Pad f (massAt f (exposure M r c)) B ∧
      ∀ i z, massAt f (exposure M r c) i z ≠ 0 → z ∈ s := by
  have hd : Controls (massAt f (exposure M r c)) X := by
    apply hx.dominated (exp_nn M r c)
    intro i
    by_cases hi : exposure M r c i = 0
    · rw [hi]
      exact hx.nn.pos _ _
    obtain ⟨z,hz,he⟩ := h i hi
    rw [← hz]
    exact he
  refine ⟨hd,hx.smaller (massAt_nn (exp_nn M r c)) hd,?_⟩
  intro i z hi
  rw [massAt,Matrix.of_apply] at hi
  split at hi
  · rename_i he
    obtain ⟨y,hy,_⟩ := h i hi
    rw [← he,← hy]
    exact y.property
  contradiction

end AH.Wick.Patch
