module

public import Pairing.MotionTube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A common middle boundary exists on every sufficiently fine sequence of bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate


open Stopping
variable {B : Type} [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "Θ" => ∑ b, u b

def before (d : B → ℕ) (k : ℕ) := univ.filter fun b => d b < k

def cuts (d : B → ℕ) := univ.filter fun S => ∃ k, S = before d k

theorem before_mem (d : B → ℕ) (k : ℕ) : before d k ∈ cuts d :=
  mem_filter.mpr ⟨mem_univ _,k,rfl⟩

theorem before_le (d : B → ℕ) {k l : ℕ} (h : k ≤ l) : before d k ⊆ before d l :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2.trans_le h)⟩

theorem cuts_ordered (d : B → ℕ) : Ordered (cuts d) := by
  intro S hs T ht
  obtain ⟨k,rfl⟩ := (mem_filter.mp hs).2
  obtain ⟨l,rfl⟩ := (mem_filter.mp ht).2
  exact (le_total k l).imp (before_le d) (before_le d)

theorem before_step (hd : Function.Injective d) (ht : 0 ≤ Θ)
    (hm : ∀ b, u b ≤ Θ/4) (k : ℕ) :
    elapsed u (before d (k+1)) ≤ elapsed u (before d k) + Θ/4 := by
  by_cases h : ∃ b, d b = k
  · obtain ⟨b,rfl⟩ := h
    have he : before d (d b+1) = insert b (before d (d b)) := by
      ext a
      simp [before,le_iff_eq_or_lt,hd.eq_iff]
    rw [he,elapsed,sum_insert (by simp [before]),elapsed,add_comm (u b)]
    exact add_le_add le_rfl (hm b)
  have he : before d (k+1) = before d k := by
    ext b
    have hn : d b ≠ k := fun e => h ⟨_,e⟩
    simp only [before,mem_filter,mem_univ,true_and]
    omega
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem cuts_join (hd : Function.Injective d) (ht : 0 < Θ)
    (hm : ∀ b, u b ≤ Θ/4) : joins (cuts d) u (3*Θ/4) := by
  have hit : ∃ k, Θ/2 ≤ elapsed u (before d k) := by
    have he : before d (univ.sup d + 1) = univ := by
      ext b
      exact mem_filter.trans ⟨fun h => h.1,fun h => ⟨h,Nat.lt_succ_of_le (le_sup h)⟩⟩
    exact ⟨_,by rw [he,elapsed]; exact half_le_self ht.le⟩
  have h := Nat.find_spec hit
  have hn : Nat.find hit ≠ 0 := by
    intro e
    rw [e] at h
    simp [elapsed,before] at h
    linarith only [ht,h]
  let k := Nat.find hit - 1
  have hk : Nat.find hit = k+1 := by unfold k; omega
  have he := Nat.find_min hit (show k < Nat.find hit by omega)
  have ha : elapsed u (before d (Nat.find hit)) ≤ 3*Θ/4 := by
    rw [hk]
    linarith only [before_step hd ht.le hm k,he]
  refine ⟨_,before_mem _ (Nat.find hit),ha,?_⟩
  have he' : elapsed u (before d (Nat.find hit)) +
      elapsed u (before d (Nat.find hit))ᶜ = Θ := sum_add_sum_compl _ _
  linarith only [h,he',ht]

end AH.Census.Group.Heat.Motion
