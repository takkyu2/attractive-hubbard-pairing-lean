module

public import Pairing.HullMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An arbitrarily strong internal source leaves the boundary and the cutoff wall fixed -/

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
local notation "M₂" => spacetime δ t U μ β i T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

omit [LinearOrder σ] in
theorem buffered_cols (h : Insulated d S k r₁ c₁) (hd : ∀ x y, d x y ≤ length g x y)
    (hg : Geometry d) (hh : Tiled (finePins I T) Λ A)
    (hm : masked χ M₀ W) : Buffered Wᵀ c₁ r₁ χ π₀ d := by
  intro u v hv
  obtain ⟨hu,⟨j,rfl⟩,hx⟩ := rim_ne hv
  have he : W (r₁ j) u = M₀ (r₁ j) u := by
    by_contra hn
    have ht := h.distance (.inr hu) (hm _ _ hn).2
    rw [hg.self] at ht
    omega
  rw [Matrix.transpose_apply,he,split_spacetime,Matrix.add_apply,
    hh.left (fun i hh => hu ⟨i,hh⟩) j,zero_add] at hx
  exact ⟨(hg.swap _ _).le.trans ((hd _ _).trans (pulse_span g hx)),fun _ => h.distance (.inr hu)⟩

include he hk

theorem cutoff_fixed (hm : masked χ M₂ W)
    (hd : ∀ x y, d x y ≤ length g x y)
    (hc : ∀ u v, M₀ u v ≠ M₂ u v → χ u = 0) :
    Abrupt M₀ W χ π₀ d := by
  intro u v h
  rw [hidden_wall hm] at h
  refine ⟨(hd _ _).trans (defect_near g he hk hc h),?_⟩
  by_contra! hn
  have hh : M₀ u v = M₂ u v := of_not_not fun hu => hn.1 (hc _ _ hu)
  exact h (by rw [wall,Matrix.of_apply,(fence_binary _).resolve_left hn.1,
    (fence_binary _).resolve_left hn.2,mul_one,one_mul,hh,sub_self])

end AH.Sweep.Beacon
