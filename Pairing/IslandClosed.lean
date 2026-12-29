module

public import Pairing.IslandAbsorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only the original boundary access is needed in the final estimate -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

variable [DecidableEq ι] [DecidableEq τ] [DecidableEq σ]
local notation "G₀" => M⁻¹
local notation "G₁" => M'⁻¹

local notation "E₀" => exposure M r c
local notation "E₁" => exposure Mᵀ c r
local notation "T₀" => massAt f E₀
local notation "T₁" => massAt f E₁

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}
local notation "Q₀" => (Matrix.map (M⁻¹) abs)
local notation "Q₁" => (Matrix.map (M'⁻¹) abs)
local notation "Q₂" => (Matrix.map (M'⁻¹ - M⁻¹) abs)

variable (h : Cover M M' r c r' c' χ)
  (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
  (hm : M.det ≠ 0) (hm' : M'.det ≠ 0)
  (g : Profile W C) (hw : ∀ x y, 0 < W x y) (ht : Pad f (massAt f (exposure Mᵀ c r)) B) (hy : Pad f Y B)
  (ha₀ : 0 ≤ a) (hh : 0 ≤ H) (hd : 0 ≤ D)
  (hk : Controls (((island M' r' c') - (island M r c))) (D • ((Matrix.submatrix W f f)))) (hu : Facing M M' r c r' c' f W a)
  (hb : Controls ((massAt f (exposure Mᵀ c r))ᵀ * ((Matrix.map (M⁻¹) abs)) * (massAt f (exposure M r c))) (H • W)) (hr : Controls ((massAt f (exposure Mᵀ c r))ᵀ * ((Matrix.map (M⁻¹) abs)) * Y) (H • W))
  (hs : feedback a B C H < 1) (hs' : Patch.reaction a B C D H (H+F) ≤ F)

include h ha ha' hm hm' g hw ht hy ha₀ hh hd hk hu hb hr hs hs'

theorem Cover.after :
    Controls (T₁ᵀ * Q₁ * Y) ((H+F) • W) := by
  refine absorb (H := H + Patch.reaction a B C D H 0) hw hs ?_ ?_
  · rw [reaction_affine] at hs'
    linarith only [hs']
  intro z hz h'
  have h₁ : Controls G₁ (Q₀ + Q₂) := by
    have h₀ : Controls G₀ Q₀ := fun _ _ => le_rfl
    have h₂ : Controls (G₁-G₀) Q₂ := fun _ _ => le_rfl
    have he := h₀.add h₂
    rw [add_comm G₀,sub_add_cancel] at he
    exact he
  have hp := ht.controlled hy h₁
  rw [Matrix.mul_add,Matrix.add_mul] at hp
  have hj := hr.add (h.reaction ha ha' hm hm' g ht hy ha₀ hh hz hd hk hu hb h')
  rw [← add_smul,reaction_affine,← add_assoc] at hj
  exact hp.chain hj

theorem Cover.all_probes (hx : Pad f X B) (hf : 0 ≤ F)
    (hl : Controls (Xᵀ * Q₀ * T₀) (H • W)) :
    Controls (Xᵀ * Q₂ * Y) (F • W) := by
  have ht' := h.after ha ha' hm hm' g hw ht hy ha₀ hh hd hk hu hb hr hs hs'
  apply (h.reaction ha ha' hm hm' g hx hy ha₀ hh (add_nonneg hh hf) hd hk hu hl ht').mono
  exact fun i j => mul_le_mul_of_nonneg_right hs' (hw i j).le

end AH.Wick.Patch
