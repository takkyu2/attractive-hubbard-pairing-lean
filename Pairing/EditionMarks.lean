module

public import Pairing.EditionLaw
public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport joint packing bounds from the true law to a disjoint family of recordings -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝒯" => Record X (side n)
local notation "𝓜" => spacetime δ t U μ β i₀

variable [Fintype Ω]
local notation "𝔼" => Edition C J Ω δ n t U μ β i₀

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕆" => Edition.coin D₀
local notation "𝕡" => Edition.prob D₀
local notation "𝔽" => Edition.closed D₀

local notation "𝕒" => Edition.singleClosed D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)

open Veil QXY.Ray
variable {α : Mean Ω} {P₀ : Mean (Record X (side n))} {H p₀ : ℝ}
local notation "𝕏" => Beacon.samples δ t U μ β i₀ (side n)
local notation "𝔼₀" => (𝒯 × Ω)
local notation "𝕮" => 0 < Cubic.Mass.total 𝕏

variable [Fintype J] {Z₀ : Record X (side n) × Ω → Finset C}

def sufficient (b c H : ℝ) (Z₀ : 𝔼₀ → Finset C) :=
  ∀ j (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths),
    (D₀.scene j).accepted r (shut _) f → (𝓜 (𝔽 j r f)).det ≠ 0 →
    ∀ o, o ∉ Z₀ (𝔽 j r f,𝕆 j) → H ≤ (D₀.scene j).tests.leftover b c r f o

theorem restrict (hs : 𝕒) (hα : ∀ x, 𝕡 x = Quotas.prob α x) (hz : 𝕮)
    (F : 𝔼₀ → ℝ) (hF : ∀ z, 0 ≤ F z) :
    (𝕍).sum (fun j r f => F (𝔽 j r f,𝕆 j)) ≤ 𝕫 * mixLaw α ((𝕏).law hz) F := by
  rw [D₀.closed_sum hs (fun x T => F (T,x)),← D₀.average hα hz]
  refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (D₀.closed_nn _ _) (hF _)

theorem marks (hs : 𝕒) (hα : ∀ x, 𝕡 x = Quotas.prob α x) (hz : 𝕮)
    (hm : 𝕫 / 2 ≤ (𝕍).mass) (hp : 0 ≤ p₀)
    (hr : Rare (mixLaw α ((𝕏).law hz)) ρ Z₀ (p₀/2))
    (he : D₀.sufficient b c H Z₀) : (𝕍).marks b c H ρ p₀ := by
  obtain ⟨W,k₀,hW,hj⟩ := hr
  refine ⟨fun j r f s => W (𝔽 j r f,𝕆 j) s,k₀,fun _ _ _ => hW.bound _,?_,?_⟩
  · intro j r f o h ho
    obtain ⟨ht,hd⟩ := D₀.live r f h
    refine hW.covers _ _ (Classical.byContradiction fun hn => ?_)
    exact ho.not_ge ((he j r f ht hd o hn).trans_eq (D₀.stock _ _ j r f o).symm)
  intro S hS
  by_cases hx : S.Nonempty
  · have hZ : 0 < 𝕫 := by rw [← D₀.samples_eq]; exact hz
    have hM : 0 ≤ (𝕍).mass := (half_pos hZ).le.trans hm
    have ht : 𝕫 ≤ (𝕍).mass * 2 := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hm
    refine (D₀.restrict hs hα hz (seen W S) (fun _ => bit_nn _)).trans ?_
    refine (mul_le_mul ht (hj S hS)
      ((mixLaw α ((𝕏).law hz)).nonneg fun _ => bit_nn _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hx.card_pos.ne')
      (fee_pos (by positivity : 0 ≤ p₀/2) S)).trans (price_union hp S)) hM
  rw [not_nonempty_iff_eq_empty.mp hx]
  simp [Veil.fee,QXY.Ray.bit,Album.mass]

end Edition

end AH.Fibre.Lane
