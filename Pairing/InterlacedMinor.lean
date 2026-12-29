module

public import Pairing.Interlace
public import Pairing.Multilinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Principal minors for insertions between arbitrary pure background steps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick

variable {n k : ℕ} {X : Type} [Fintype X] (P Q : Fin n → Single X)
  (x y : Fin n → X)

def sources := interleave (fun i => (f (x i))ᵀ) (fun j => f (y j))
def quiet := (ordered (fun i => P i*Q i)).trace

def markedTrace (i j : Fin n) :=
  (ordered (fun s =>
    P s * (if s = i then (f (x s))ᵀ else 1) * (Q s * (if s = j then f (y s) else 1)))).trace

def responseMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => epsilon i j * markedTrace P Q x y i j / quiet P Q

theorem quiet_eq : amplitude (interleave P Q) (sources x y) ∅ = quiet P Q := by
  simp only [amplitude,field,notMem_empty,ite_false,mul_one,quiet,interleave_prod]

theorem marked_eq (i j : Fin n) :
    amplitude (interleave P Q) (sources x y) {last j,first i} = markedTrace P Q x y i j := by
  have h (k : Fin n) : first k ∈ ({last j,first i} : Finset _) ↔ k = i := by
    simp [positions,first_mono.injective.eq_iff]
  have h' (k : Fin n) : last k ∈ ({last j,first i} : Finset _) ↔ k = j := by
    simp [last_mono.injective.eq_iff,(positions i k).symm]
  rw [amplitude,ordered_pairs]
  simp only [markedTrace,field,sources,h,h',interleave_first,interleave_last]

def mark (i : Fin n) := P i * (f (x i))ᵀ * (Q i * f (y i))

theorem selected_eq (S : Finset (Fin n)) :
    amplitude (interleave P Q) (sources x y)
      (slots (first ∘ selection S) ∪ slots (last ∘ selection S)) =
    (ordered (fun i => if i ∈ S then mark P Q x y i else P i*Q i)).trace := by
  let W := slots (first ∘ selection S) ∪ slots (last ∘ selection S)
  have h (i : Fin n) : first i ∈ W ↔ i ∈ S := by
    simp [W,slots,first_mono.injective.eq_iff,(fun j => (positions i j).symm),
      ← mem_selection S,Set.mem_range]
  have h' (i : Fin n) : last i ∈ W ↔ i ∈ S := by
    simp [W,slots,last_mono.injective.eq_iff,positions,← mem_selection S,Set.mem_range]
  rw [amplitude,ordered_pairs]
  congr 2
  funext i
  unfold W at h h'
  by_cases e : i ∈ S <;> simp only [field,h,h',e,ite_true,ite_false,
    sources,interleave_first,interleave_last,mul_one,mark]

theorem resp_submatrix (h : Fin k → Fin n) :
    (quiet P Q)⁻¹ • entries (interleave P Q) (sources x y) (first ∘ h) (last ∘ h) =
      (-1:ℝ) • (responseMatrix P Q x y).submatrix h h := by
  ext i j
  simp only [entries,Function.comp_apply,Matrix.of_apply,marked_eq,sign_sites,Matrix.smul_apply,
    smul_eq_mul,responseMatrix,Matrix.submatrix_apply,div_eq_mul_inv]
  ring

variable (hp : ∀ i, Pure (P i)) (hq : ∀ i, Pure (Q i)) (hz : quiet P Q ≠ 0)
include hp hq hz

theorem principal (S : Finset (Fin n)) :
    (ordered (fun i => if i ∈ S then mark P Q x y i else P i*Q i)).trace =
      quiet P Q * ((responseMatrix P Q x y).submatrix (selection S) (selection S)).det := by
  have hu (i) : Pure (interleave P Q i) := by
    simp only [interleave]
    split
    · exact hp _
    exact hq _
  have hm := (selection S).strictMono
  have he := minor (interleave P Q) (sources x y) hu (first_mono.comp hm) (last_mono.comp hm)
    (fun i j => positions _ _)
    (fun i => ⟨x (selection S i),by simp [sources,interleave_first]⟩)
    (fun i => ⟨y (selection S i),by simp [sources,interleave_last]⟩)
    (by rwa [quiet_eq])
  rw [selected_eq,quiet_eq,sign_slots hm,resp_submatrix,det_smul,Fintype.card_fin,
    ← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at he
  exact (div_eq_iff hz).mp he |>.trans (mul_comm ..)

theorem simultaneous (a b : Fin n → ℝ) :
    (ordered (fun i => a i • (P i*Q i) + b i • mark P Q x y i)).trace =
      quiet P Q * (pencil (responseMatrix P Q x y) a b).det :=
  multi _ _ a b _ _ (principal P Q x y hp hq hz)

end AH.Wick
