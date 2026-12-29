module

public import Pairing.SocketTerms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact reconstruction from the partial log correction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {R : Type} [Fintype R]
  (W : I → Pick Y → X → ℝ) (G : Graph I (Pick Y) X R)
  (M : (I → Pick Y) → (I → X) → Finset I → SqR σ)
  {f f' : I → X}

variable [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "L₀" => (line r w)
local notation "H₀" => (mass A L₀ ∅ (M L₀ f ∅))
local notation "H₁" => (mass A L₀ univ (M L₀ f univ))

def determined {I Y X Z : Type} (M : (I → Pick Y) → (I → X) → Finset I → Z) :=
  ∀ l l' f f' S, (∀ i ∈ S, l i = l' i ∧ f i = f' i) → M l f S = M l' f' S

def correction (l : I → Pick Y) (f : I → X) (S : Finset I) :=
  Real.log (A.mass l S (M l f S)) - price W G l f S

local notation "V₀" => (correction A W G M)

theorem local_correction (hm : determined M) : Graph.localTo V₀ := by
  intro l l' f f' S h
  rw [correction,correction,local_price W G _ _ _ _ _ h,hm _ _ _ _ _ h,
    A.agree (fun i hi => (h i hi).1)]

theorem reconstruct (hw : ∀ i, 0 ≤ W i (L₀ i) (f i))
    (hi : Background.inside G W L₀ f univ)
    (he : 0 < H₀) (he' : 0 < H₁) :
    H₀ * ((∏ i, W i (L₀ i) (f i)) * G.tiltFactor V₀ L₀ f) = H₁ := by
  rw [Graph.tiltFactor,← mul_assoc (∏ i, W i (L₀ i) (f i)),← full_price W G hw hi,
    ← Real.exp_add,correction,correction,zero_price]
  rw [show price W G L₀ f univ + (Real.log H₁ - price W G L₀ f univ - (Real.log H₀ - 0)) =
      Real.log H₁ - Real.log H₀ by ring,Real.exp_sub,Real.exp_log he',Real.exp_log he,
    mul_div_cancel₀ _ he.ne']

end Socket
end AH.Fibre.Lane
