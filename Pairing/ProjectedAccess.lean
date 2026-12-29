module

public import Pairing.ScreenMany
public import Pairing.Veil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restrict the majorant to any subset and the contacts to exterior degrees of freedom -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {C H a : ℝ}
  {W : SqR Ω} {L : Matrix κ Ω ℝ} {R : Matrix Ω κ ℝ} {Q : SqR κ}

variable {σ ι : Type} [Fintype σ] [Fintype ι]

theorem part_sum {s : ι → Ω} (hs : Function.Injective s) {f : Ω → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ∑ i, f (s i) ≤ ∑ u, f u := by
  rw [← sum_image hs.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i

theorem Profile.part (g : Profile W C) {s : ι → Ω} (hs : Function.Injective s) :
    Profile (W.submatrix s s) C := by
  have hw : Controls (W.submatrix s s) (W.submatrix s s) := fun i j => g.nn (s i) (s j)
  refine ⟨g.cost,fun i => g.diag _,fun i j => g.symm _ _,hw,(hw.mul hw).mono ?_⟩
  intro i j
  apply le_trans _ ((le_abs_self _).trans (g.convolution (s i) (s j)))
  simp only [Matrix.mul_apply,Matrix.submatrix_apply]
  exact part_sum hs (f := fun k => W (s i) k * W k (s j))
    (fun k => mul_nonneg (g.nn.pos _ _) (g.nn.pos _ _))

theorem tension_restrict {l r : σ → ℝ} {v w : κ → σ}
    (hv : Function.Injective v) (hw : Function.Injective w)
    {G : SqR σ} (hg : Controls G G) (hl : ∀ z, 0 ≤ l z) (hr : ∀ z, 0 ≤ r z) :
    tension (l ∘ v) (r ∘ w) (G.submatrix w v) ≤ tension l r G := by
  apply le_trans _ (part_sum hv (f := fun i => l i * ∑ j, r j * G j i)
    (fun i => mul_nonneg (hl _) (sum_nonneg fun _ _ => mul_nonneg (hr _) (hg.pos _ _))))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (part_sum hw (f := fun j => r j * G j (v i)) (fun j => mul_nonneg (hr _) (hg.pos _ _))) (hl _)

omit [Fintype Ω] in
theorem double_entry (L : Matrix κ Ω ℝ) (R : Matrix Ω κ ℝ) (Q : SqR κ) (x y : Ω) :
    (R*Q*L) x y = tension (fun u => L u y) (R x) Q := by
  rw [Matrix.mul_apply,tension]
  exact sum_congr rfl fun i _ => by rw [Matrix.mul_apply,mul_comm]

omit [Fintype Ω] in
theorem access_restrict {G : SqR σ} {l r : Ω → σ → ℝ} {v w : κ → σ}
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hl : ∀ z i, 0 ≤ l z i) (hr : ∀ z i, 0 ≤ r z i) (hg : Controls G G)
    (hh : 0 ≤ H) (hc : ∀ x y, tension (l y) (r x) G ≤ H * W x y) :
    Access W (Matrix.of fun i z => l z (v i)) (Matrix.of fun z i => r z (w i))
      (G.submatrix w v) H := by
  have h₁ := Controls.reflect (A := Matrix.of fun i z => l z (v i)) (fun _ _ => hl _ _)
  have h₂ := Controls.reflect (A := Matrix.of fun z i => r z (w i)) (fun _ _ => hr _ _)
  have h₃ : Controls (G.submatrix w v) (G.submatrix w v) := fun i j => hg _ _
  refine ⟨hh,h₁,h₂,h₃,((h₂.mul h₃).mul h₁).mono ?_⟩
  intro i j
  rw [double_entry]
  exact (tension_restrict hv hw hg (hl j) (hr i)).trans (hc i j)

end AH.Wick.Patch
