module

public import Pairing.CAR
public import Pairing.SymmetricPart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hamiltonian and grand canonical trace -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
open scoped Kronecker

namespace AH
section Gibbs
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_square (A : Matrix ι ι ℝ) :
    (Aᵀ * A).trace = ∑ i, ∑ j, (A j i)^2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

omit [DecidableEq ι] in
theorem trace_square_pos {A : Matrix ι ι ℝ} (h : A ≠ 0) : 0 < (Aᵀ * A).trace := by
  rw [trace_square]
  obtain ⟨i,j,he⟩ : ∃ i j, A j i ≠ 0 := by
    by_contra! k
    exact h (Matrix.ext fun j i => k i j)
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i, mem_univ _, sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero he⟩⟩

theorem gibbs_sqrt {A : Matrix ι ι ℝ} (ha : A.IsSymm) :
    ∃ S : Matrix ι ι ℝ, S.IsSymm ∧ IsUnit S ∧ exp A = S*S := by
  exact ⟨_, (ha.smul (1/2:ℝ)).exp, Matrix.isUnit_exp _, (exp_half _).symm⟩

theorem partition_pos [Nonempty ι] {A : Matrix ι ι ℝ} (ha : A.IsSymm) :
    0 < (exp A).trace := by
  obtain ⟨S,hs,hu,e⟩ := gibbs_sqrt ha
  have h := trace_square_pos hu.ne_zero
  rw [e]
  rwa [hs.eq] at h

theorem thermal_square {A : Matrix ι ι ℝ} (ha : A.IsSymm) (B : Matrix ι ι ℝ) :
    0 ≤ (exp A * (Bᵀ*B)).trace := by
  obtain ⟨S,hs,_,e⟩ := gibbs_sqrt ha
  have h : 0 ≤ ((B*S)ᵀ * (B*S)).trace := by
    rw [trace_square]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [transpose_mul, hs.eq, mul_assoc, ← mul_assoc Bᵀ, ← mul_assoc, trace_mul_cycle] at h
  rwa [e]

theorem thermal_square_pos {A : Matrix ι ι ℝ} (ha : A.IsSymm) {B : Matrix ι ι ℝ}
    (hb : B ≠ 0) : 0 < (exp A * (Bᵀ*B)).trace := by
  obtain ⟨S,hs,hu,e⟩ := gibbs_sqrt ha
  have h := trace_square_pos (show B*S ≠ 0 from fun hz => hb (hu.mul_right_cancel (by simpa using hz)))
  rw [transpose_mul, hs.eq, mul_assoc, ← mul_assoc Bᵀ, ← mul_assoc, trace_mul_cycle] at h
  rwa [e]

end Gibbs
variable {X I : Type} [Fintype X]

theorem num_symm (s : Bool) (x : X) : (num s x).IsSymm := by
  simp only [IsSymm, num, transpose_mul, transpose_transpose]

theorem hop_t (s : Bool) (x y : X) : (hop s x y)ᵀ = hop s y x := by
  simp only [hop, transpose_mul, transpose_transpose]

theorem pair_t (x y : X) : (pair x y)ᵀ = pair y x := by
  simp only [pair, transpose_mul, transpose_transpose]

theorem num_eq (x : X) : num false x * num true x = pair x x := by
  rw [num_up, num_down, ← mul_kronecker_mul, mul_one, one_mul, pair_tensor, transfer, ft_f]

theorem N_symm (X : Type) [Fintype X] : (N X).IsSymm := by
  simp only [IsSymm, N, transpose_sum, transpose_add, (num_symm _ _).eq]

theorem double_symm (X : Type) [Fintype X] : (double X).IsSymm := by
  simp only [IsSymm, double, num_eq, transpose_sum, pair_t]

def rev (a : Arc X I) : Arc X I := (a.1,!a.2)

omit [Fintype X] in
@[simp] theorem rev_rev (a : Arc X I) : rev (rev a) = a := by simp [rev]
variable [AddCommGroup X] [Fintype I]

omit [Fintype X] [Fintype I] in
@[simp] theorem src_rev (δ : I → X) (a : Arc X I) : src δ (rev a) = dst δ a := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

omit [Fintype X] [Fintype I] in
@[simp] theorem dst_rev (δ : I → X) (a : Arc X I) : dst δ (rev a) = src δ a := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

omit [AddCommGroup X] in
theorem sum_rev {M : Type} [AddCommMonoid M] (g : Arc X I → M) :
    ∑ a, g (rev a) = ∑ a, g a :=
  Equiv.sum_comp (Equiv.mk rev rev rev_rev rev_rev) g

theorem kinetic_symm (δ : I → X) : (kinetic δ).IsSymm := by
  rw [IsSymm, kinetic, transpose_sum]
  conv_rhs => rw [← sum_rev]
  simp only [transpose_add, hop_t, src_rev, dst_rev]

theorem H_symm (δ : I → X) (t U μ : ℝ) : (H δ t U μ).IsSymm := by
  simp only [IsSymm, H, transpose_sub, transpose_smul, (kinetic_symm δ).eq,
    (double_symm X).eq, (N_symm X).eq]

variable (δ : I → X) (t U μ β : ℝ)

theorem heat_symm : (heat δ t U μ β).IsSymm := ((H_symm δ t U μ).smul (-β)).exp

theorem Z_pos : 0 < Z δ t U μ β := partition_pos ((H_symm δ t U μ).smul (-β))

theorem avg_one : avg δ t U μ β 1 = 1 := by
  rw [avg, mul_one]
  exact div_self (Z_pos δ t U μ β).ne'

theorem avg_add (A B : Op X) : avg δ t U μ β (A + B) =
    avg δ t U μ β A + avg δ t U μ β B := by
  rw [avg, Matrix.mul_add, trace_add, add_div]; rfl

theorem avg_sub (A B : Op X) : avg δ t U μ β (A - B) =
    avg δ t U μ β A - avg δ t U μ β B := by
  rw [avg, Matrix.mul_sub, trace_sub, sub_div]; rfl

theorem avg_smul (r : ℝ) (A : Op X) : avg δ t U μ β (r • A) = r * avg δ t U μ β A := by
  rw [avg, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc]; rfl

theorem avg_sum {α : Type} (D : Finset α) (A : α → Op X) :
    avg δ t U μ β (∑ i ∈ D, A i) = ∑ i ∈ D, avg δ t U μ β (A i) := by
  simp only [avg, Finset.mul_sum, trace_sum, Finset.sum_div]

theorem avg_t (A : Op X) : avg δ t U μ β Aᵀ = avg δ t U μ β A := by
  rw [avg, ← trace_transpose, transpose_mul, transpose_transpose, (heat_symm _ _ _ _ _).eq,
    trace_mul_comm]; rfl

theorem avg_square (A : Op X) : 0 ≤ avg δ t U μ β (Aᵀ * A) :=
  div_nonneg (thermal_square ((H_symm δ t U μ).smul (-β)) A) (Z_pos δ t U μ β).le

theorem avg_square_pos {A : Op X} (ha : A ≠ 0) : 0 < avg δ t U μ β (Aᵀ * A) :=
  div_pos (thermal_square_pos ((H_symm δ t U μ).smul (-β)) ha) (Z_pos δ t U μ β)

theorem G_symm (x y : X) : G δ t U μ β x y = G δ t U μ β y x := by
  rw [G, ← avg_t, pair_t]; rfl

theorem G_CS (x y : X) :
    2 * G δ t U μ β x y ≤ G δ t U μ β x x + G δ t U μ β y y := by
  have h := avg_square δ t U μ β (b x - b y)
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, avg_sub, avg_sub, avg_sub] at h
  change 0 ≤ G δ t U μ β x x - G δ t U μ β x y - (G δ t U μ β y x - G δ t U μ β y y) at h
  rw [G_symm δ t U μ β y x] at h
  linarith

end AH
