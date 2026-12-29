module

public import Pairing.WickSigns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Wick's determinant for ordered single-colour traces with arbitrary pins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick

variable {n k : ℕ} {X : Type} [Fintype X] (P F : Fin n → Single X)

def orientation : ℕ → ℝ
  | 0 => 1
  | k+1 => (-1:ℝ)^k * orientation k

theorem orientation_sq (k : ℕ) : orientation k ^ 2 = 1 := by
  induction k with
  | zero => simp [orientation]
  | succ k ih =>
    rw [orientation,mul_pow,ih,← pow_mul,mul_comm k 2,pow_mul,neg_one_sq,one_pow,mul_one]

def entries (c a : Fin k → Fin n) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => swap (c i) (a j) * amplitude P F {a j,c i}

variable (hp : ∀ i, Pure (P i))

include hp in
theorem recurrence {c a : Fin (k+1) → Fin n}
    (hc : StrictMono c) (ha : StrictMono a) (hd : ∀ i j, c i ≠ a j)
    (hf : ∀ i, Creates F (c i)) (hg : ∀ i, Destroys F (a i)) :
    amplitude P F ∅ * amplitude P F (slots c ∪ slots a) =
      ∑ j, -(before (grade (slots c ∪ slots a)) (c 0) * before (grade (slots c ∪ slots a)) (a j)) *
        (amplitude P F {a j,c 0} *
          amplitude P F (slots (c ∘ Fin.succ) ∪ slots (a ∘ j.succAbove))) := by
  let C := (slots c).erase (c 0)
  have h₁ : c 0 ∉ slots a := disjoint_left.mp (separated hd) (slot_mem c 0)
  have h₂ : insert (c 0) (C ∪ slots a) = slots c ∪ slots a := by
    unfold C
    rw [← insert_union,insert_erase (slot_mem c 0)]
  have h₃ (i : Fin n) (hi : i ∈ C) : Creates F i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_erase.mp hi).2
    exact hf j
  have h₄ (i : Fin n) (hi : i ∈ slots a) : Destroys F i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hg j
  have he := contraction P F (c 0) C (slots a) hp (by simp [C,h₁]) (hf 0) h₃ h₄
    (by rw [h₂]; exact even_grade hc ha hd)
  have hu (j : Fin (k+1)) : (C ∪ slots a).erase (a j) =
      slots (c ∘ Fin.succ) ∪ slots (a ∘ j.succAbove) := by
    have hne : a j ∉ slots c := disjoint_right.mp (separated hd) (slot_mem a j)
    have heq : slots (c ∘ Fin.succ) = C := by rw [← Fin.succAbove_zero,slots_omit hc]
    rw [heq,slots_omit ha]
    ext x
    by_cases h : x = a j
    · subst x; simp [C,hne]
    simp [C,h]
  rw [h₂] at he
  have hs : ∀ (g : Fin n → ℝ), ∑ x ∈ slots a, g x = ∑ j, g (a j) :=
    fun _ => sum_image ha.injective.injOn
  rw [hs] at he
  simp_rw [hu] at he
  apply_fun (fun z : ℝ => before (grade (slots c ∪ slots a)) (c 0) * z) at he
  rw [mul_add,← mul_assoc,← sq,before_first_sq hc ha hd,one_mul,mul_zero] at he
  rw [eq_neg_of_add_eq_zero_left he,Finset.mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  ring

include hp in
theorem determinant {c a : Fin k → Fin n}
    (hc : StrictMono c) (ha : StrictMono a) (hd : ∀ i j, c i ≠ a j)
    (hf : ∀ i, Creates F (c i)) (hg : ∀ i, Destroys F (a i)) :
    (amplitude P F ∅)^k * amplitude P F (slots c ∪ slots a) =
      orientation k * switches c a * amplitude P F ∅ * (entries P F c a).det := by
  induction k with
  | zero => simp [slots,orientation,switches]
  | succ k ih =>
    rw [pow_succ,mul_assoc,recurrence P F hp hc ha hd hf hg,Matrix.det_succ_row_zero,
      Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hh := ih (hc.comp Fin.strictMono_succ) (ha.comp j.strictMono_succAbove)
      (fun i l => hd i.succ (j.succAbove l)) (fun i => hf i.succ)
      (fun l => hg (j.succAbove l))
    have e : (entries P F c a).submatrix Fin.succ j.succAbove =
        entries P F (c ∘ Fin.succ) (a ∘ j.succAbove) := rfl
    rw [e,orientation]
    have el : entries P F c a 0 j = swap (c 0) (a j) * amplitude P F {a j,c 0} := rfl
    rw [el]
    let b := before (grade (slots c ∪ slots a))
    let v := amplitude P F {a j,c 0}
    let z := amplitude P F ∅
    let m := slots (c ∘ Fin.succ) ∪ slots (a ∘ j.succAbove)
    rw [show z^k * (-(b (c 0)*b (a j)) * (v * amplitude P F m)) =
      -(b (c 0)*b (a j)) * v * (z^k * amplitude P F m) by ring]
    dsimp only [m,z,b,v]
    rw [hh]
    have es := cofactor_sign hc ha hd j
    linear_combination (norm := ring)
      (amplitude P F {a j,c 0} * orientation k * amplitude P F ∅ *
        (entries P F (c ∘ Fin.succ) (a ∘ j.succAbove)).det) * es

include hp in
theorem minor {c a : Fin k → Fin n}
    (hc : StrictMono c) (ha : StrictMono a) (hd : ∀ i j, c i ≠ a j)
    (hf : ∀ i, Creates F (c i)) (hg : ∀ i, Destroys F (a i))
    (hz : amplitude P F ∅ ≠ 0) :
    amplitude P F (slots c ∪ slots a) / amplitude P F ∅ =
      orientation k * switches c a * ((amplitude P F ∅)⁻¹ • entries P F c a).det := by
  rw [Matrix.det_smul,Fintype.card_fin,inv_pow]
  have he := determinant P F hp hc ha hd hf hg
  field_simp
  linear_combination he

end AH.Wick
