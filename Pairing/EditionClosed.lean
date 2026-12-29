module

public import Pairing.EditionCost
public import Pairing.EditionImage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closed observables recovered on the retained part of the randomized record measure -/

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

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕆" => Edition.coin D₀
local notation "𝔽" => Edition.closed D₀

local notation "𝕔" => Edition.closedWeight D₀


def kept (x : Ω) (T : 𝒯) :=
  ∃ j, 𝕆 j = x ∧ ∃ r f, (D₀.scene j).accepted r (shut _) f ∧ 𝔽 j r f = T

def singleClosed :=
  ∀ j j' r f r' f', (D₀.scene j).accepted r (shut _) f →
    (D₀.scene j').accepted r' (shut _) f' → 𝕆 j = 𝕆 j' →
    𝔽 j r f = 𝔽 j' r' f' → j = j'

theorem same_closed (j : J) (r r' : (D₀.scene j).L.Perm) (f f' : (D₀.scene j).L.Paths)
    (h : (D₀.scene j).accepted r (shut _) f) (h' : (D₀.scene j).accepted r' (shut _) f')
    (he : 𝔽 j r f = 𝔽 j r' f') : r = r' ∧ f = f' := by
  obtain ⟨hr,_,hf⟩ := (D₀.checked j).recover _ _ _ _ _ _ (.inl rfl) (.inl rfl) h.2 h'.2 he
  exact ⟨hr,hf⟩

local notation "𝔻" => Edition.kept D₀
local notation "𝕒" => Edition.singleClosed D₀

variable [Fintype J]

theorem closed_sum (hs : 𝕒) (F : Ω → 𝒯 → ℝ) :
    (𝕍).sum (fun j r f => F (𝕆 j) (𝔽 j r f)) =
      ∑ x, ∑ T, if 𝔻 x T then 𝕔 x T * F x T else 0 := by
  have h := merge_records (α := fun j => (D₀.scene j).L.Perm × (D₀.scene j).L.Paths)
    𝕆 (fun j a => 𝔽 j a.1 a.2)
    (fun j a => (D₀.scene j).accepted a.1 (shut _) a.2)
    (fun j a a' ha ha' he => Prod.ext_iff.mpr (D₀.same_closed j _ _ _ _ ha ha' he))
    (fun j j' a a' => hs j j' a.1 a.2 a'.1 a'.2)
    (fun x T => 𝕔 x T * F x T)
  change (∑ j, ∑ r : (D₀.scene j).L.Perm, ∑ f : (D₀.scene j).L.Paths,
    (𝕍).cost j r f * F (𝕆 j) (𝔽 j r f)) = _
  simp only [Fintype.sum_prod_type,Prod.exists] at h
  simp only [D₀.cost,ite_mul,zero_mul]
  refine h.trans (sum_congr rfl fun x _ => sum_congr rfl fun T _ => ?_)
  by_cases hp : 𝔻 x T
  · rw [ite_eq_left hp]
    exact ite_eq_left hp
  rw [ite_eq_right hp]
  exact ite_eq_right hp

theorem retained (hs : 𝕒) :
    (𝕍).mass = ∑ x, ∑ T, if 𝔻 x T then 𝕔 x T else 0 := by
  simpa only [Album.mass,mul_one] using D₀.closed_sum hs (fun _ _ => 1)

end Edition

end AH.Fibre.Lane
