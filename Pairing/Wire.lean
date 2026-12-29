module

public import Pairing.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# An open line bound for a signed sum

Grow a partial assignment at a vertex without a prescribed outgoing edge.
The signed sum over the complement is preserved at each step. An estimate
for closed partial assignments suffices, even if individual summands have
either sign.
-/

@[expose] public section
noncomputable section
open Classical Finset

namespace AH.Wire
variable {E V : Type}

structure Network (E V : Type) where
  src : E → V
  dst : E → V
  next : E → Finset E
  link : ∀ i, ∀ j ∈ next i, src j = dst i

variable (g : Network E V)

def tips (F : Finset E) : Finset E := F.filter fun i => ∀ j ∈ F, g.src j ≠ g.dst i

theorem tip {F : Finset E} {i : E} :
    i ∈ tips g F ↔ i ∈ F ∧ ∀ j ∈ F, g.src j ≠ g.dst i := mem_filter

theorem fresh {F : Finset E} {i j : E} (hi : i ∈ tips g F) (hj : j ∈ g.next i) : j ∉ F :=
  fun h => (tip g |>.mp hi).2 j h (g.link i j hj)

theorem shrink {F : Finset E} {i j : E} (hj : j ∈ g.next i) :
    tips g (insert j F) ⊆ insert j ((tips g F).erase i) := by
  intro k hk
  obtain ⟨h,k'⟩ := (tip g).mp hk
  rcases mem_insert.mp h with e|e
  · exact mem_insert.mpr (.inl e)
  refine mem_insert.mpr (.inr (mem_erase.mpr ⟨?_,(tip g).mpr ⟨e,?_⟩⟩))
  · rintro rfl
    exact k' j (mem_insert_self ..) (g.link _ _ hj)
  exact fun a ha => k' a (mem_insert_of_mem ha)

def tilt (c : E → ℝ) (p : V → ℝ) (i : E) := c i * Real.exp (p (g.dst i) - p (g.src i))

theorem closed_product {F : Finset E} (hi : Set.InjOn g.dst F)
    (hf : tips g F = ∅) (c : E → ℝ) (p : V → ℝ) :
    ∏ i ∈ F, tilt g c p i = ∏ i ∈ F, c i := by
  have hsub : F.image g.dst ⊆ F.image g.src := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    by_contra he
    have hh : i ∈ tips g F := (tip g).mpr ⟨h,fun j hj e => he (mem_image.mpr ⟨j,hj,e⟩)⟩
    rw [hf] at hh
    exact notMem_empty _ hh
  have hc := card_image_of_injOn hi
  have he := eq_of_subset_of_card_le hsub (card_image_le.trans_eq hc.symm)
  have hi' : Set.InjOn g.src F := card_image_iff.mp (he ▸ hc)
  have e : (∑ i ∈ F, p (g.dst i)) = ∑ i ∈ F, p (g.src i) := by
    rw [← sum_image hi,← sum_image hi',he]
  simp only [tilt,prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,e,sub_self,
    Real.exp_zero,mul_one]

variable (c d : E → ℝ) (p : V → ℝ) (Z : ℝ)

def cap (F : Finset E) := Z * (∏ i ∈ F, tilt g c p i) * ∏ i ∈ tips g F, d i

variable (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 1 ≤ d i) (hz : 0 ≤ Z)
  (hs : ∀ i, (∑ j ∈ g.next i, tilt g c p j * d j) ≤ d i)
theorem extend_prod (hd : ∀ i, 1 ≤ d i) {F S : Finset E} (h : F ⊆ S) :
    ∏ i ∈ F, d i ≤ ∏ i ∈ S, d i := by
  rw [← prod_sdiff h]
  apply le_mul_of_one_le_left (prod_nonneg fun i _ => zero_le_one.trans (hd i))
  simpa only [prod_const_one] using prod_le_prod₀
    (s := S \ F) (f := fun _ => (1:ℝ)) (g := d) (fun _ _ => zero_le_one) (fun i _ => hd i)

include hc hd hz

theorem cap_nonneg (F : Finset E) : 0 ≤ cap g c d p Z F :=
  mul_nonneg (mul_nonneg hz (prod_nonneg (fun i _ =>
    mul_nonneg (hc i) (Real.exp_pos _).le))) (prod_nonneg fun i _ => zero_le_one.trans (hd i))

include hs in
theorem cap_step {F : Finset E} {i : E} (hi : i ∈ tips g F) :
    (∑ j ∈ g.next i, cap g c d p Z (insert j F)) ≤ cap g c d p Z F := by
  let P := Z * (∏ k ∈ F, tilt g c p k) * ∏ k ∈ (tips g F).erase i, d k
  have ht (k : E) : 0 ≤ tilt g c p k := mul_nonneg (hc _) (Real.exp_pos _).le
  have hp : 0 ≤ P := mul_nonneg (mul_nonneg hz (prod_nonneg fun k _ => ht k))
    (prod_nonneg fun k _ => zero_le_one.trans (hd k))
  have he (j : E) (hj : j ∈ g.next i) : cap g c d p Z (insert j F) ≤
      P * (tilt g c p j * d j) := by
    have hn := fresh g hi hj
    have hn' : j ∉ (tips g F).erase i := fun h => hn ((tip g).mp (mem_of_mem_erase h)).1
    rw [cap,prod_insert hn]
    apply (mul_le_mul_of_nonneg_left
      (extend_prod d hd (shrink (F := F) g hj))
      (mul_nonneg hz (mul_nonneg (ht _) (prod_nonneg fun k _ => ht k)))).trans
    rw [prod_insert hn']
    unfold P
    exact le_of_eq (by ring)
  apply (sum_le_sum he).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs i) hp).trans_eq
  rw [cap,← prod_erase_mul _ d hi]
  unfold P
  ring

variable [Fintype E] (R : Finset E) (T : Finset E → ℝ)
  (start : ∀ F, R ⊆ F → T F ≠ 0 → Set.InjOn g.dst F)
  (grow : ∀ F, R ⊆ F → ∀ i ∈ tips g F, T F = ∑ j ∈ g.next i, T (insert j F))
  (stop : ∀ F, R ⊆ F → tips g F = ∅ → |T F| ≤ Z * ∏ i ∈ F, c i)
include hs start grow stop

set_option linter.unusedSectionVars false in
theorem estimate (F : Finset E) (hf : R ⊆ F) : |T F| ≤ cap g c d p Z F := by
  by_cases he : T F = 0
  · rw [he,abs_zero]
    exact cap_nonneg g c d p Z hc hd hz F
  rcases (tips g F).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [cap,closed_product g (start F hf he) h,h,prod_empty,mul_one]
    exact stop F hf h
  rw [grow F hf i hi]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (cap_step g c d p Z hc hd hz hs hi)
  refine sum_le_sum fun j hj => ?_
  exact estimate (insert j F) (hf.trans (subset_insert ..))
termination_by Fintype.card E - F.card
decreasing_by
  have h := fresh g hi hj
  have h' := card_le_univ (insert j F)
  rw [card_insert_of_notMem h] at h' ⊢
  omega

end AH.Wire
