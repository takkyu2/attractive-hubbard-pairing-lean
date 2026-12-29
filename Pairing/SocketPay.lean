module

public import Pairing.SocketFrame
public import Pairing.BgShape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise disintegration including invalid paths of weight zero -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

variable {C : Type} (L : Frame C)
  {ρ : C → C → ℕ} {q b y ε : ℝ} {D k : ℕ}
  [Fintype σ] [DecidableEq σ]
  (A : Socket L.I L.Y σ) (M : (L.I → Pick L.Y) → L.Paths → Finset L.I → SqR σ)

variable {L A M} {r r₀ : L.Perm} {w : L.I → Option Bool} {f f₀ : L.Paths}
local notation "L₀" => (line r w)
local notation "H₀" => (Socket.mass A (line r₀ (shut _)) ∅ (M (line r₀ (shut _)) f₀ ∅))
local notation "H₁" => (Ends.value (Socket.links A L₀ univ) (M L₀ f univ))
local notation "R₀" => Frame.measured L A M

theorem base_eq (hm : Socket.determined M) :
    H₀ = A.mass L₀ ∅ (M L₀ f ∅) := by
  rw [hm _ L₀ _ f _ (by simp)]
  exact A.agree (by simp) _

theorem paid_inside (ha : A.Distinct) (hm : Socket.determined M) (hw : singly w)
    (hi : Background.inside L.g L.W L₀ f univ)
    (h₀ : (A.links L₀ ∅).valid (M L₀ f ∅))
    (h₁ : (A.links L₀ univ).valid (M L₀ f univ)) :
    H₀ * (R₀).weight r w f = H₁ := by
  rw [base_eq (r := r) (w := w) (f := f) hm,← ha.mass hw]
  exact A.reconstruct L.W L.g M (fun _ => L.nn _ _ _) hi
    (by rw [ha.mass hw]; exact Ends.admitted h₀)
    (by rw [ha.mass hw]; exact Ends.admitted h₁)

theorem zero_outside (hi : ¬Background.inside L.g L.W L₀ f univ) :
    L.weight r w f = 0 := by
  by_contra hn
  change L.weight r w f ≠ 0 at hn
  rw [Frame.weight,Graph.tiltFactor,Graph.factor,mul_ne_zero_iff,
    mul_ne_zero_iff,prod_ne_zero_iff,prod_ne_zero_iff] at hn
  exact hi ⟨hn.1,fun e _ _ => hn.2.1 _ (mem_univ e)⟩

theorem disintegrate (ha : A.Distinct) (hm : Socket.determined M) (hw : singly w)
    (h : Background.inside L.g L.W L₀ f univ →
      (A.links L₀ ∅).valid (M L₀ f ∅) ∧ (A.links L₀ univ).valid (M L₀ f univ)) :
    H₀ * (R₀).weight r w f = if Background.inside L.g L.W L₀ f univ then H₁ else 0 := by
  split
  next hi => exact paid_inside ha hm hw hi (h hi).1 (h hi).2
  next hi =>
    rw [zero_outside (L := R₀) (r := r) (w := w) (f := f) hi,mul_zero]

end AH.Fibre.Lane
