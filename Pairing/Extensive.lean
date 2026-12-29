module

public import Pairing.LocalRotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Volume-linear bounds on nested commutators

At each step only the oriented bonds meeting the current support count.
The cut-off 8 on the support size covers all orders used below.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Rotation
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X)

def iter : ℕ → Op X → Op X
  | 0, B => B
  | k+1, B => iter k (ad B (generator δ))

theorem iter_sum {α : Type} (s : Finset α) (g : α → Op X) (k : ℕ) :
    iter δ k (∑ a ∈ s, g a) = ∑ a ∈ s, iter δ k (g a) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [iter,ad_sum,ih]

def hits (D : Finset X) (a : Arc X I) := ∑ z ∈ D, incidence δ z a

omit [Fintype X] [Fintype I] in
theorem hits_nonneg (D : Finset X) (a : Arc X I) : 0 ≤ hits δ D a :=
  sum_nonneg fun _ _ => incidence_nn ..

omit [Fintype X] [Fintype I] in
theorem hits_one {D : Finset X} {a : Arc X I}
    (h : dst δ a ∈ D ∨ src δ a ∈ D) : 1 ≤ hits δ D a := by
  rcases h with h|h
  · apply le_trans _ (single_le_sum (f := fun z => incidence δ z a)
      (fun z _ => incidence_nn ..) h)
    unfold incidence; rw [ite_eq_left rfl]; split <;> norm_num
  apply le_trans _ (single_le_sum (f := fun z => incidence δ z a)
    (fun z _ => incidence_nn ..) h)
  unfold incidence; rw [ite_eq_left rfl]; split <;> norm_num

theorem hit_mass (D : Finset X) : ∑ a, hits δ D a = D.card * (4 * Fintype.card I:ℝ) := by
  unfold hits
  rw [sum_comm]
  simp only [incidence_mass,sum_const,nsmul_eq_mul]

omit [Fintype I] in
theorem one_more {D : Finset X} {A : Op X} {r : ℝ}
    (ha : Away D A) (h : Bound A r) (hr : 0 ≤ r) (a : Arc X I) :
    Bound (ad A (part (dst δ a) (src δ a))) (16 * r * hits δ D a) := by
  by_cases h' : dst δ a ∈ D ∨ src δ a ∈ D
  · have hp := part_bound (dst δ a) (src δ a)
    apply ((h.mul hp hr (by norm_num)).sub (hp.mul h (by norm_num) hr)).mono
    linarith only [mul_le_mul_of_nonneg_left (hits_one δ h') hr]
  rw [ad,(ha.comm (not_or.mp h').1 (not_or.mp h').2).eq,sub_self]
  exact (show Bound (0 : Op X) 0 by simp [Bound]).mono
    (mul_nonneg (by positivity) (hits_nonneg ..))

variable (hd : Fintype.card I ≤ 3)
include hd

theorem iter_bound (k : ℕ) {D : Finset X} {A : Op X} {r : ℝ}
    (ha : Away D A) (h : Bound A r) (hr : 0 ≤ r) (hc : D.card + 2*k ≤ 8) :
    Bound (iter δ k A) (r * 1600^k) := by
  induction k generalizing D A r with
  | zero => simpa only [iter,pow_zero,mul_one] using h
  | succ k ih =>
    have e : ad A (generator δ) = ∑ a, ad A (part (dst δ a) (src δ a)) := by
      simp only [ad,generator,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]
    rw [iter,e,iter_sum]
    apply (Bound.sum (u := fun a => 16 * r * hits δ D a * 1600^k) _).mono
    · rw [← Finset.sum_mul,← Finset.mul_sum,hit_mass,pow_succ]
      have hc' : (D.card:ℝ) ≤ 8 := by exact_mod_cast (show D.card ≤ 8 by omega)
      have hd' : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hd
      have he : (D.card:ℝ) * (4 * Fintype.card I) ≤ 8 * (4*3) := by gcongr
      linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r * 1600^k),
        show 0 ≤ r * 1600^k by positivity]
    intro a _
    let E := insert (dst δ a) (insert (src δ a) D)
    have hs : D ⊆ E := by unfold E; exact (subset_insert ..).trans (subset_insert ..)
    apply ih ((ha.mono hs).ad (away_part (by simp [E]) (by simp [E])))
      (one_more δ ha h hr a) (mul_nonneg (by positivity) (hits_nonneg ..))
    have h1 : E.card ≤ (insert (src δ a) D).card + 1 := card_insert_le ..
    have h2 := card_insert_le (src δ a) D
    omega

theorem defects_bound :
    Bound (iter δ 3 (defects X)) (8200000000 * Fintype.card X) := by
  rw [defects,iter_sum]
  apply (Bound.sum (u := fun _ => (2:ℝ)*1600^3) _).mono
  · rw [sum_const,card_univ,nsmul_eq_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  intro x _
  exact iter_bound δ hd _ (away_mismatch (mem_singleton_self x)) (mismatch_bound _) (by norm_num)
    (by simp)

theorem kinetic_bound :
    Bound (iter δ 2 (kinetic δ)) (62000000 * Fintype.card X) := by
  rw [kinetic,iter_sum]
  apply (Bound.sum (u := fun _ => (2:ℝ)*1600^2) _).mono
  · rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Arc,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    have hd' : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) (Fintype.card X)),
      Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  intro a _
  let D := ({dst δ a,src δ a} : Finset X)
  have ha : Away D (hop false (dst δ a) (src δ a) + hop true (dst δ a) (src δ a)) := by
    intro z hz s
    have e (r : Bool) := away_hop (show dst δ a ∈ D by simp [D])
      (show src δ a ∈ D by simp [D]) r z hz s
    exact ⟨(e _).1.add_left (e _).1,(e _).2.add_left (e _).2⟩
  apply iter_bound δ hd _ ha _ (by norm_num)
  · have h := card_insert_le (dst δ a) ({src δ a}:Finset X)
    rw [card_singleton] at h; unfold D; omega
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact (hop_bound ..).add (hop_bound ..)

theorem number_bound :
    Bound (iter δ 1 (N X)) (3200 * Fintype.card X) := by
  rw [N,iter_sum]
  apply (Bound.sum (u := fun _ => (2:ℝ)*1600^1) _).mono
  · rw [sum_const,card_univ,nsmul_eq_mul]; ring_nf; exact le_rfl
  intro x _
  have ha : Away {x} (num false x + num true x) := by
    intro z hz s
    have e (r : Bool) := away_num (mem_singleton_self x) r z hz s
    exact ⟨(e _).1.add_left (e _).1,(e _).2.add_left (e _).2⟩
  apply iter_bound δ hd _ ha _ (by norm_num) (by simp)
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact (hop_bound ..).add (hop_bound ..)

end AH.Rotation
