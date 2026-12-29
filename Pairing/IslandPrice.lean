module

public import Pairing.IslandTerms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A scalar bound for propagation through both sides of the edited region -/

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
local notation "D₀" => island M r c
local notation "D₁" => island M' r' c'
local notation "Δ₀" => (D₁ - D₀)
local notation "G₀" => M⁻¹
local notation "G₁" => M'⁻¹

local notation "E₀" => exposure M r c
local notation "E₁" => exposure Mᵀ c r
local notation "T₀" => massAt f E₀
local notation "T₁" => massAt f E₁
local notation "W₀" => (Matrix.submatrix W f f)

variable {X Y Z : Matrix σ Ω ℝ} {B D E F : ℝ}
local notation "Q₀" => (Matrix.map (M⁻¹) abs)
local notation "Q₁" => (Matrix.map (M'⁻¹) abs)
local notation "Q₂" => (Matrix.map (M'⁻¹ - M⁻¹) abs)

def reaction (a B C D H E : ℝ) :=
  D*(B*B) + a*(H*B*C) + a*(B*E*C) + a*(H*C*E*C)

omit [DecidableEq σ] [Fintype Ω] in
theorem Pad.controlled {S R : SqR σ} (hx : Pad f X B) (hy : Pad f Y B) (hs : Controls S R) :
    Controls (Xᵀ * S.map abs * Y) (Xᵀ * R * Y) := by
  have he : Controls (S.map abs) R := fun i j => by rw [Matrix.map_apply,abs_abs]; exact hs i j
  exact (hx.rev.mul he).mul hy.nn

set_option maxHeartbeats 550000 in
theorem Cover.reaction (h : Cover M M' r c r' c' χ)
    (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0)
    (hm : M.det ≠ 0) (hm' : M'.det ≠ 0)
    (g : Profile W C) (hx : Pad f X B) (hy : Pad f Y B)
    (ha₀ : 0 ≤ a) (hh : 0 ≤ H) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hk : Controls Δ₀ (D • W₀)) (hu : Facing M M' r c r' c' f W a)
    (hl : Controls (Xᵀ * Q₀ * T₀) (H • W)) (hr : Controls (T₁ᵀ * Q₁ * Y) (E • W)) :
    Controls (Xᵀ * Q₂ * Y) ((Patch.reaction a B C D H E) • W) := by
  have h₀ : Controls G₀ Q₀ := fun _ _ => le_rfl
  have h₁ : Controls G₁ Q₁ := fun _ _ => le_rfl
  have hs := ((hk.sub (h₀.mul (hu.left h g ha₀))).sub
    ((hu.right h g ha₀).mul h₁)).add ((h₀.mul (hu.both h g ha₀)).mul h₁)
  rw [← h.delta_all ha ha' hm hm'] at hs
  have ht : Controls (Xᵀ * (D • W₀) * Y) ((D*(B*B)) • W) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_smul]
    exact (hx.pair hy g).inflate hd
  apply (hx.controlled hy hs).chain
  simp only [Matrix.mul_add,Matrix.add_mul,Patch.reaction,add_smul]
  exact ((ht.add (Pad.bound_left g hy ha₀ hh hl)).add (Pad.bound_right g hx ha₀ he hr)).add
    (Pad.bound_both g ha₀ hh he hl hr)

end AH.Wick.Patch
