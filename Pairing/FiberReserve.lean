module

public import Pairing.FiberIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Large integrated diagonal entries force a large integrated absolute minor -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Fiber
open GibbsTrace

variable {ι Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {n : ℕ}
  {K : ι → ι → Ω → Ξ → ℝ}

theorem same_columns {u v : Fin n → ι} (hu : Function.Injective u)
    (h : ∀ i, ∃ j, v j = u i) : volume K u v = volume K u u := by
  choose σ he using h
  have hi : Function.Injective σ := by
    intro a b ha
    apply hu
    rw [← he,← he,ha]
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ ⟨hi,Finite.surjective_of_injective hi⟩
  have h' : v ∘ e = u := funext he
  rw [← permute K u v e,h']

variable [Fintype ι] [DecidableEq ι] {r : ι → ℝ}

structure Reserve (K : ι → ι → Ω → Ξ → ℝ) (r : ι → ℝ) : Prop where
  off : ∀ i, ∑ j ∈ univ.erase i, mass K i j ≤ r i
  diag : ∀ i, 2*r i ≤ mass K i i

theorem Reserve.nn (h : Reserve K r) (i : ι) : 0 ≤ r i :=
  le_trans (sum_nonneg fun _ _ => mass_nn ..) (h.off i)

theorem Reserve.cut (h : Reserve K r) (i : ι) {v : Fin n → ι}
    (hv : Function.Injective v) (s : Finset (Fin n)) (hs : ∀ j ∈ s, v j ≠ i) :
    ∑ j ∈ s, mass K i (v j) ≤ r i := by
  rw [← sum_image (f := mass K i) hv.injOn]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mass_nn ..)).trans (h.off i)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact mem_erase.mpr ⟨hs j hj,mem_univ _⟩

def Maximal (K : ι → ι → Ω → Ξ → ℝ) (n : ℕ) : Prop :=
  ∀ (u v : Fin n → ι), Function.Injective u → Function.Injective v → volume K u v ≤ volume K u u

variable (h : Reserve K r) {u v : Fin (n+1) → ι}

omit [Fintype ι] [DecidableEq ι] in
theorem smaller (hu : Function.Injective u) (i : Fin (n+1)) :
    Function.Injective (u ∘ i.succAbove) := hu.comp Fin.succAbove_right_injective

include h

theorem restricted_cost (ih : Maximal K n) (hu : Function.Injective u)
    (hv : Function.Injective v) (i : Fin (n+1)) (s : Finset (Fin (n+1)))
    (hs : ∀ j ∈ s, v j ≠ u i) :
    ∑ j ∈ s, cost K u v i j ≤ r (u i) * volume K (u ∘ i.succAbove) (u ∘ i.succAbove) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.cut _ hv s hs) (nonneg ..))
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (ih _ _ (smaller hu i) (smaller hv j)) (mass_nn ..)

theorem pivot (ih : Maximal K n) (hu : Function.Injective u) (i : Fin (n+1)) :
    r (u i) * volume K (u ∘ i.succAbove) (u ∘ i.succAbove) ≤ volume K u u := by
  have he := restricted_cost h ih hu hu i (univ.erase i)
    (fun j hj e => (mem_erase.mp hj).1 (hu e))
  have hd := mul_le_mul_of_nonneg_right (h.diag (u i))
    (nonneg K (u ∘ i.succAbove) (u ∘ i.succAbove))
  have ht := expand_lower K u u i
  unfold cost at ht he
  linarith only [he,ht,hd]

theorem maximal (k : ℕ) : Maximal K k := by
  induction k with
  | zero => intro u v _ _; rw [Subsingleton.elim u v]
  | succ k ih =>
    intro u v hu hv
    by_cases e : ∀ i, ∃ j, v j = u i
    · exact le_of_eq (same_columns hu e)
    push Not at e
    obtain ⟨i,hi⟩ := e
    exact (expand_upper K u v i).trans
      ((restricted_cost h ih hu hv i univ (fun j _ => hi j)).trans (pivot h ih hu i))

theorem large {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) :
    ∏ i, r (w i) ≤ volume K w w := by
  induction k with
  | zero => simp [volume,tested,Matrix.det_isEmpty]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    exact (mul_le_mul_of_nonneg_left (ih _ (smaller hw 0)) (h.nn (w 0))).trans
      (pivot h (maximal h k) hw 0)

end AH.Fiber
