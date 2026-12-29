module

public import Pairing.HullSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An explicit sufficient collar of labels for the interior and its cutoff -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

def Insulated {α : Type} (d : Label m X → Label m X → ℕ) (S : Finset (Label m X)) (k : ℕ)
    (r c : α → Point X I (side n)) :=
  ∀ y, ∀ z ∈ S, d (labelAt m k y) z < 4096 → y ∈ Set.range r ∧ y ∈ Set.range c

variable {α : Type} {r c : α → Point X I (side n)}

omit [AddCommGroup X] in
theorem Insulated.distance (h : Insulated d S k r c)
    (hu : u ∉ Set.range r ∨ u ∉ Set.range c) (hv : χ v = 0) :
    4096 ≤ d (π₀ u) (π₀ v) := by
  have hi : π₀ v ∈ S := by
    by_contra hn
    rw [fence,ite_eq_right hn] at hv
    exact one_ne_zero hv
  exact le_of_not_gt fun hz => hu.elim (fun hu' => hu' (h u _ hi hz).1)
    (fun hu' => hu' (h u _ hi hz).2)

theorem Insulated.depth (h : Insulated d S k r c) (hd : ∀ x y, d x y ≤ length g x y)
    (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L) :
    deep δ T r c L 300 χ := by
  intro z hz
  refine ⟨separation g z.2,space_lip g _,separation_self g _,?_⟩
  intro y hy
  have hh := length_age (m := m) g hL ht z y
  rw [length_swap] at hh
  by_contra he
  have hl := not_and_or.mp he
  have hu := (h.distance hl hz).trans (hd _ _)
  omega

omit [LinearOrder σ] in
theorem buffered_rows (h : Insulated d S k r₁ c₁) (hd : ∀ x y, d x y ≤ length g x y)
    (hh : Tiled (finePins I T) Λ A) : Buffered M₀ r₁ c₁ χ π₀ d := by
  intro u v hv
  obtain ⟨hu,⟨j,rfl⟩,hx⟩ := rim_ne hv
  rw [split_spacetime,Matrix.add_apply,hh.right (fun i he => hu ⟨i,he⟩) j,zero_add] at hx
  exact ⟨(hd _ _).trans (pulse_span g hx),fun _ => h.distance (.inl hu)⟩

end AH.Sweep.Beacon
