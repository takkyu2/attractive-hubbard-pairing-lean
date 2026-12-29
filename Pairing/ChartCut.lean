module

public import Pairing.Complement

/-! # Express the two cutoff matrices on the original grid -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ : Type}
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ}

def matchAt (χ : σ → ℝ) (r : ι → σ) (r' : τ → σ) :=
  Matrix.of fun i j => if r i = r' j then χ (r i) else 0

def wall (M M' : SqR σ) (χ : σ → ℝ) :=
  Matrix.of fun i j => χ i * M' i j - M i j * χ j

structure Cover (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (χ : σ → ℝ) : Prop where
  ri : Function.Injective r
  ci : Function.Injective c
  ri' : Function.Injective r'
  ci' : Function.Injective c'
  rs : Set.range r = Set.range r'
  cs : Set.range c = Set.range c'
  rows : ∀ u, u ∉ Set.range r → ∀ z, M u z = M' u z
  cols : ∀ z, z ∉ Set.range c → ∀ u, M u z = M' u z
  incoming : ∀ u, u ∉ Set.range r → ∀ i, M u (c' i) ≠ 0 → χ (c' i) = 1
  outgoing : ∀ z, z ∉ Set.range c → ∀ i, M (r i) z ≠ 0 → χ (r i) = 1

variable [Fintype ι] [Fintype τ]

omit [Fintype ι] in
theorem match_left (h : Function.Injective r') (he : Set.range r = Set.range r')
    (M : SqR σ) (w : κ → σ) (i : ι) (j : κ) :
    (matchAt χ r r' * M.submatrix r' w) i j = χ (r i) * M (r i) (w j) := by
  obtain ⟨k,hk⟩ := show r i ∈ Set.range r' by rw [← he]; exact ⟨_,rfl⟩
  rw [Matrix.mul_apply,sum_eq_single k]
  · simp [matchAt,hk]
  · intro b _ hn
    have hh : r i ≠ r' b := fun e => hn (h (e.symm.trans hk.symm))
    simp [matchAt,hh]
  simp

omit [Fintype τ] in
theorem match_right (h : Function.Injective c) (he : Set.range c = Set.range c')
    (M : SqR σ) (v : κ → σ) (i : κ) (j : τ) :
    (M.submatrix v c * matchAt χ c c') i j = M (v i) (c' j) * χ (c' j) := by
  obtain ⟨k,hk⟩ := show c' j ∈ Set.range c by rw [he]; exact ⟨_,rfl⟩
  rw [Matrix.mul_apply,sum_eq_single k]
  · simp [matchAt,hk]
  · intro b _ hn
    have hh : c b ≠ c' j := fun e => hn (h (e.trans hk.symm))
    simp [matchAt,hh]
  simp

namespace Cover

variable (h : Cover M M' r c r' c' χ)
include h

omit [Fintype ι] [Fintype τ] in
theorem equal (e : Chart r v) (w : κ → σ) : M.submatrix v w = M'.submatrix v w :=
  Matrix.ext fun i _ => h.rows _ (e.away i) _

omit [Fintype ι] in
theorem left (d : Chart c w) :
    matchAt χ r r' * M'.submatrix r' w = M.submatrix r w := by
  ext i j
  rw [match_left h.ri' h.rs,Matrix.submatrix_apply,← h.cols _ (d.away j)]
  by_cases hz : M (r i) (w j) = 0
  · rw [hz,mul_zero]
  rw [h.outgoing _ (d.away j) i hz,one_mul]

omit [Fintype τ] in
theorem right (e : Chart r v) :
    M.submatrix v c * matchAt χ c c' = M'.submatrix v c' := by
  ext i j
  rw [match_right h.ci h.cs,Matrix.submatrix_apply,← h.rows _ (e.away i)]
  by_cases hz : M (v i) (c' j) = 0
  · rw [hz,zero_mul]
  rw [h.incoming _ (e.away i) j hz,mul_one]

theorem cut :
    flux (M.submatrix r c) (M'.submatrix r' c') (matchAt χ r r') (matchAt χ c c') =
      (wall M M' χ).submatrix r c' := by
  ext i j
  rw [flux,Matrix.sub_apply,match_left h.ri' h.rs,match_right h.ci h.cs]
  rfl

end Cover
end AH.Wick.Patch
