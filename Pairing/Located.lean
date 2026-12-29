module

public import Pairing.WallSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Factor the change of the Schur complement through the active boundary labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

omit [Fintype σ] in
theorem lateral (g : Profile W C) (hl : ∀ z i, 0 ≤ l z i) (hp : ∀ z i, 0 ≤ p z i)
    (i j : σ) (s t : α) (e : α → Ω) (ha : 0 ≤ a) :
    a * W (e s) (e t) * l s i * p t j ≤
      a * ∑ y, (∑ x, l x i * W (e x) (e y)) * p y j := by
  rw [mul_assoc, mul_assoc a]
  apply mul_le_mul_of_nonneg_left _ ha
  apply le_trans _ (single_le_sum (s := univ)
    (f := fun y => (∑ x, l x i * W (e x) (e y)) * p y j)
    (fun _ _ => mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (hl _ _) (g.nn.pos _ _))
      (hp _ _)) (mem_univ t))
  rw [← mul_assoc,mul_comm (W _ _)]
  exact mul_le_mul_of_nonneg_right (single_le_sum
    (f := fun x => l x i * W (e x) (e t)) (fun _ _ => mul_nonneg (hl _ _) (g.nn.pos _ _))
    (mem_univ s)) (hp _ _)

variable [DecidableEq ι] [DecidableEq τ]

def Located (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (χ : σ → ℝ)
    (f : σ → Ω) (W : SqR Ω) (a : ℝ) :=
  ∀ i, i ∉ Set.range r → ∀ j, j ∉ Set.range c → ∀ x y u z,
    M i (c x) ≠ 0 → M' (r' y) j ≠ 0 → wall M M' χ (r u) (c' z) ≠ 0 →
      |(M.submatrix r c)⁻¹ x u| * |(M'.submatrix r' c')⁻¹ z y| ≤
        a * (W (f i) (f (r u)) * W (f (r u)) (f j))

def Tagged (M : SqR σ) (r c : ι → σ) (f : σ → Ω) (e : α → Ω) (l : α → σ → ℝ) :=
  ∀ i, exposure M r c i ≠ 0 → ∃ s, e s = f i ∧ exposure M r c i ≤ l s i

set_option maxHeartbeats 400000 in
theorem Cover.local_load (h : Cover M M' r c r' c' χ)
    (h₁ : (M.submatrix r c).det ≠ 0) (h₂ : (M'.submatrix r' c').det ≠ 0)
    (g : Profile W C) (hl : ∀ z i, 0 ≤ l z i) (hp : ∀ z i, 0 ≤ p z i)
    (hr : Tagged M r c f e l) (hc : Tagged Mᵀ c r f e p)
    (hg : Located M M' r c r' c' χ f W a)
    (hb : ∀ z, rowBill (wall M M' χ) f z ≤ b)
    (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (ev : Chart r v) (cw : Chart c w) :
    Controls (load (M.submatrix r c) (M.submatrix r w) (M.submatrix v c) -
       load (M'.submatrix r' c') (M'.submatrix r' w) (M'.submatrix v c'))
      (coat (Matrix.of fun i z => l z (v i)) (W.submatrix e e)
        (Matrix.of fun z j => p z (w j)) (a*b*C)) := by
  rw [cross_identity _ _ _ _ _ _ (matchAt χ r r') (matchAt χ c c') h₁ h₂
    (h.left cw) (h.right ev),h.cut]
  intro i j
  have hC := g.cost
  have h₀ : 0 ≤ a*b*C := by positivity
  refine (around _ _ _ (m := a*b*C * W (f (v i)) (f (w j))) i j (fun x y hx hy =>
    focus h.ri h.ci' g hb ha hb' _ _ (fun u z => hg _ (ev.away i) _ (cw.away j) x y u z hx hy))).trans ?_
  have he : leftSize (M.submatrix v c) i = exposure M r c (v i) := by
    rw [exposure,ite_eq_right (ev.away i)]; rfl
  have he' : rightSize (M'.submatrix r' w) j = exposure Mᵀ c r (w j) := by
    rw [h.exposure_eq,exposure,ite_eq_right (show w j ∉ Set.range c' by rw [← h.cs]; exact cw.away j)]
    rfl
  simp only [he,he',coat,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply]
  have hn : 0 ≤ a*b*C * ∑ y, (∑ x, l x (v i) * W (e x) (e y)) * p y (w j) :=
    mul_nonneg h₀ (sum_nonneg fun _ _ => mul_nonneg
      (sum_nonneg fun _ _ => mul_nonneg (hl _ _) (g.nn.pos _ _)) (hp _ _))
  by_cases hi : exposure M r c (v i) = 0
  · rw [hi,mul_zero,zero_mul]; exact hn
  by_cases hj : exposure Mᵀ c r (w j) = 0
  · rw [hj,mul_zero]; exact hn
  obtain ⟨s,hs,hvs⟩ := hr _ hi
  obtain ⟨t,ht,hwt⟩ := hc _ hj
  rw [← hs,← ht]
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hvs
    (mul_nonneg h₀ (g.nn.pos _ _))) hwt (exp_nn ..)
    (mul_nonneg (mul_nonneg h₀ (g.nn.pos _ _)) (hl _ _))) (lateral g hl hp _ _ _ _ e h₀)

end AH.Wick.Patch
