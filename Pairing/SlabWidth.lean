module

public import Pairing.SlabMask

/-! # The diameter of cut labels only uses the coarse time width and the inner spatial diameter -/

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
local notation "t₁" => (Sweep.tick (Sweep.width X I))
local notation "V₀" => Fintype.card X
local notation "Y" => dilate t U

open Wire
variable {j' k₁ : Coord m}

theorem strip_distance (hj : j' ∈ stripTimes m k' d r) (hk : k₁ ∈ stripTimes m k' d r) :
    rad (j' - k₁) ≤ r/k' - d/k' := by
  have hh (p q : Coord m) (hp : p ∈ stripTimes m k' d r) (hq : q ∈ stripTimes m k' d r)
      (h : q.val ≤ p.val) : rad (p - q) ≤ r/k' - d/k' := by
    have hu := (mem_filter.mp hp).2
    have hv := (mem_filter.mp hq).2
    have hl : rad (((p.val-q.val : ℕ) : Coord m)) ≤ p.val-q.val := by
      simpa [rad] using Beacon.walk (0 : Coord m) (p.val-q.val)
    rw [Nat.cast_sub h,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hl
    exact hl.trans (by omega)
  rcases le_total k₁.val j'.val with h|h
  · exact hh j' k₁ hj hk h
  rw [Beacon.turn]
  exact hh k₁ j' hk hj h

omit [Fintype X] [Fintype B] in
theorem slab_distance (h : ∀ x ∈ Y₂, ∀ y ∈ Y₂, separation G y x + (r/k' - d/k') ≤ Z₁)
    {p q : Label m X} (hp : p ∈ slab m k' d r Y₂) (hq : q ∈ slab m k' d r Y₂) :
    Beacon.length G p q ≤ Z₁ := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨h₃,h₄⟩ := mem_product.mp hq
  exact (Nat.add_le_add_left (strip_distance h₁ h₃) _).trans (h _ h₄ _ h₂)

omit [Fintype B] in
theorem slab_sight (he : side n = side m*k') (hk : 0 < k')
    (hl : a₁ < z₀) (hr : z₀ ≤ a₂) (hg : a₂.val = a₁.val + 2*short θ (side n))
    (hs : a₂.val + 2*V₀ < side n)
    (h : ∀ x ∈ Y₂, ∀ y ∈ Y₂, separation G y x + ((a₂.val+2*V₀)/k' - a₁.val/k') ≤ Z₁) :
    Sight G Y₂ a₁ a₂ z₀ θ (slab m k' a₁.val (a₂.val+2*V₀) Y₂) k' Z₁ := by
  refine ⟨hl,hr,hg,hs,?_,?_⟩
  · intro τ x h₁ h₂ hx
    have ht : a₁.val ≤ stageAt τ ∧ stageAt τ ≤ a₂.val := by
      have hm : Monotone (stageAt (N := side n) (a := Sweep.width X I)) :=
        fun _ _ hv => Nat.div_le_div_right (Nat.sub_le_sub_right hv 1)
      have ha := hm h₁.le
      have hb := hm h₂
      rw [pinSlot,stage_clock] at ha hb
      exact ⟨ha,hb⟩
    exact ite_eq_left (in_slab he hk ht.1 (ht.2.trans (Nat.le_add_right ..)) hx)
  intro v u hv hv' hu hu' x hx y hy
  have h₁ := in_slab he hk (d := a₁.val) (r := a₂.val+2*V₀) (z := t₁ v)
    (by rw [Sweep.tick,stage_clock]; exact hv) (by rw [Sweep.tick,stage_clock]; omega) hx
  have h₂ := in_slab he hk (d := a₁.val) (r := a₂.val+2*V₀) (z := t₁ u)
    (by rw [Sweep.tick,stage_clock]; omega) (by rw [Sweep.tick,stage_clock]; exact hu') hy
  exact ⟨ite_eq_left h₁,ite_eq_left h₂,slab_distance h h₂ h₁⟩

end AH.Census.Group
