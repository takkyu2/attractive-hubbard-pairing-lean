module

public import Pairing.WardProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Time-order signs for a Laplace expansion -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
variable {n k : ℕ}

def slots (c : Fin k → Fin n) : Finset (Fin n) := univ.image c

theorem slot_mem (c : Fin k → Fin n) (i : Fin k) : c i ∈ slots c :=
  mem_image_of_mem c (mem_univ _)

theorem slots_omit {c : Fin (k+1) → Fin n} (h : StrictMono c) (i : Fin (k+1)) :
    slots (c ∘ i.succAbove) = (slots c).erase (c i) := by
  ext x
  simp only [slots,mem_image,mem_erase,mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨h.injective.ne (i.succAbove_ne j),_,rfl⟩
  rintro ⟨hne,j,rfl⟩
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr (ne_of_apply_ne c hne)
  exact ⟨l,rfl⟩

theorem separated {c a : Fin k → Fin n} (h : ∀ i j, c i ≠ a j) :
    Disjoint (slots c) (slots a) := by
  apply disjoint_left.mpr
  intro x hc ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  obtain ⟨j,_,he⟩ := mem_image.mp ha
  exact h i j he.symm

theorem even_grade {c a : Fin k → Fin n} (hc : StrictMono c) (ha : StrictMono a)
    (hd : ∀ i j, c i ≠ a j) :
    (∏ i, grade (slots c ∪ slots a) i) = 1 := by
  rw [grade_total,card_union_of_disjoint (separated hd),slots,slots,
    card_image_of_injective _ hc.injective,card_image_of_injective _ ha.injective,
    ← two_mul,pow_mul,neg_one_sq,one_pow]

def swap (i j : Fin n) : ℝ := if i < j then -1 else 1
def switches (c a : Fin k → Fin n) := ∏ i, ∏ j, swap (c i) (a j)

theorem swap_sym {i j : Fin n} (h : i ≠ j) : swap j i = -swap i j := by
  rcases h.lt_or_gt with h|h
  · simp [swap,h,not_lt_of_ge h.le]
  simp [swap,h,not_lt_of_ge h.le]

theorem swap_sq (i j : Fin n) : swap i j ^ 2 = 1 := by unfold swap; split <;> simp

theorem swap_prod_sq {ι : Type} [Fintype ι] (f g : ι → Fin n) :
    (∏ i, swap (f i) (g i))^2 = 1 := by rw [← prod_pow]; simp [swap_sq]

theorem switch_sq (c a : Fin k → Fin n) : switches c a ^ 2 = 1 := by
  rw [switches,← prod_pow]
  exact prod_eq_one fun i _ => swap_prod_sq (fun _ => c i) a

theorem before_eq {c a : Fin k → Fin n} (hc : StrictMono c) (ha : StrictMono a)
    (hd : ∀ i j, c i ≠ a j) (t : Fin n) :
    before (grade (slots c ∪ slots a)) t =
      (∏ i, swap (c i) t)*(∏ j, swap (a j) t) := by
  have hg (S : Finset (Fin n)) :
      before (grade S) t = ∏ i ∈ S, swap i t := by
    rw [before,← univ_inter S,← prod_ite_mem]
    apply prod_congr rfl
    intro i _
    simp [grade,swap]
    split_ifs <;> simp_all
  rw [hg,prod_union (separated hd),slots,slots,prod_image hc.injective.injOn,
    prod_image ha.injective.injOn]

theorem predecessors {a : Fin k → Fin n} (ha : StrictMono a) (j : Fin k) :
    ∏ i, swap (a i) (a j) = (-1:ℝ)^j.val := by
  simp only [swap,ha.lt_iff_lt,← prod_filter]
  rw [show univ.filter (fun i => i < j) = Iio j by ext i; simp,prod_const,Fin.card_Iio]

variable {c a : Fin (k+1) → Fin n} (hc : StrictMono c) (ha : StrictMono a)
  (hd : ∀ i j, c i ≠ a j)
include hc ha hd

theorem first_sign :
    before (grade (slots c ∪ slots a)) (c 0) =
      (-1:ℝ)^(k+1) * ∏ j, swap (c 0) (a j) := by
  rw [before_eq hc ha hd,predecessors hc,Fin.val_zero,pow_zero,one_mul]
  simp_rw [fun j => swap_sym (hd 0 j)]
  rw [prod_neg,card_univ,Fintype.card_fin]

theorem cofactor_sign (j : Fin (k+1)) :
    - (before (grade (slots c ∪ slots a)) (c 0) *
        before (grade (slots c ∪ slots a)) (a j)) *
      switches (c ∘ Fin.succ) (a ∘ j.succAbove) =
      (-1:ℝ)^k * switches c a * ((-1:ℝ)^j.val * swap (c 0) (a j)) := by
  rw [first_sign hc ha hd,before_eq hc ha hd,predecessors ha]
  have he : switches c a =
      (∏ l, swap (c 0) (a l)) * ((∏ i : Fin k, swap (c i.succ) (a j)) *
        switches (c ∘ Fin.succ) (a ∘ j.succAbove)) := by
    rw [switches,Fin.prod_univ_succ]
    congr 1
    rw [switches,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => Fin.prod_univ_succAbove _ j
  rw [he,Fin.prod_univ_succ (fun i => swap (c i) (a j)),pow_succ]
  ring

theorem before_first_sq : before (grade (slots c ∪ slots a)) (c 0)^2 = 1 := by
  rw [first_sign hc ha hd,mul_pow,← pow_mul,mul_comm (k+1) 2,pow_mul,neg_one_sq,one_pow,one_mul]
  exact swap_prod_sq (fun _ => c 0) a

end AH.Wick
