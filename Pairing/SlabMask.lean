module

public import Pairing.RideFrame

/-! # A coarse rectangle contains every fine instant of the cut and both strings of fields -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}

open Wick.Clock.ArrayCore Sweep.Beacon
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ u v : Fin (side n)}
  {Y₁ Y₂ : Finset X} {l m r d k' a Z₁ : ℕ} {b' θ : ℝ}
  {G : Spectral.Grid δ (side l)} {Z Z' : Finset (Label m X)}
  {M : ℕ} {ν H D₀ R : ℝ} {i : I}
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k')
local notation "Y" => dilate t U

def stripTimes (m k l r : ℕ) : Finset (Coord m) :=
  univ.filter fun j => l/k ≤ j.val ∧ j.val ≤ r/k

def slab (m k l r : ℕ) (S : Finset X) := stripTimes m k l r ×ˢ S

omit [Fintype X] [AddCommGroup X] in
theorem slab_card (m k l r : ℕ) (S : Finset X) :
    (slab m k l r S).card ≤ (r/k + 1 - l/k)*S.card := by
  rw [slab,card_product]
  apply Nat.mul_le_mul_right
  have h : (stripTimes m k l r).card ≤ (Icc (l/k) (r/k)).card :=
    card_le_card_of_injOn ZMod.val (fun _ hj => mem_Icc.mpr (mem_filter.mp hj).2)
      (ZMod.val_injective _).injOn
  simpa [Nat.card_Icc] using h

variable (he : side n = side m*k') (hk : 0 < k')
  {z : FineTime n X I} {x : X}
include he hk

omit [Fintype B] [AddCommGroup X] in
theorem in_slab (hl : d ≤ stageAt z) (hr : stageAt z ≤ r) (hx : x ∈ Y₂) :
    π₀ (z,x) ∈ slab m k' d r Y₂ := by
  apply mem_product.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hx⟩
  change d/k' ≤ (bandOf m k' z).val ∧ (bandOf m k' z).val ≤ r/k'
  rw [band_val he hk]
  exact ⟨Nat.div_le_div_right hl,Nat.div_le_div_right hr⟩

omit [Fintype B] [AddCommGroup X] in
theorem in_time (hz : π₀ (z,x) ∈ slab m k' d r Y₂) :
    d/k' ≤ stageAt z/k' ∧ stageAt z/k' ≤ r/k' ∧ x ∈ Y₂ := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  have h : d/k' ≤ (bandOf m k' z).val ∧ (bandOf m k' z).val ≤ r/k' :=
    (mem_filter.mp h₁).2
  rw [band_val he hk] at h
  exact ⟨h.1,h.2,h₂⟩

omit [Fintype B] in
theorem slab_inner (hu : u.val+k' ≤ d) (hv : r+k' ≤ v.val)
    (hz : fence (n := n) (I := I) (slab m k' d r Y₂) k' (z,x) = 0) :
    zone I Y₂ u v (z,x) = 0 := by
  have hl : π₀ (z,x) ∈ slab m k' d r Y₂ := by
    unfold fence at hz
    split at hz
    · assumption
    exact (one_ne_zero hz).elim
  obtain ⟨h₁,h₂,hx⟩ := in_time he hk hl
  have hh : u.val < stageAt z := by
    have h := Nat.div_le_div_right (c := k') hu
    rw [Nat.add_div_right _ hk] at h
    exact lt_of_not_ge fun ha => Nat.not_succ_le_self _ ((h.trans h₁).trans (Nat.div_le_div_right ha))
  have hh' : stageAt z < v.val := by
    have h := Nat.div_le_div_right (c := k') hv
    rw [Nat.add_div_right _ hk] at h
    exact lt_of_not_ge fun ha => Nat.not_succ_le_self _ ((h.trans (Nat.div_le_div_right ha)).trans h₂)
  rcases stamp_cases z with rfl|⟨w,j,rfl⟩
  · rw [stage_zero] at hh; omega
  rw [stage_clock] at hh hh'
  exact ite_eq_left ⟨hx,stamp_lt.mpr (.inl hh), (stamp_lt.mpr (.inl hh')).le⟩

end AH.Census.Group
