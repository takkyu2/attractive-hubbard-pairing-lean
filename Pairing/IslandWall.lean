module

public import Pairing.IslandFar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a localized wall estimate to the three boundary bounds -/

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
local notation "F₀" => (wall M M' χ)

def ByRim (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ)
    (u v i j : σ) :=
  (u = i ∨ rim M r c u i ≠ 0) ∧ (v = j ∨ rim M'ᵀ c' r' v j ≠ 0) ∧
    (rim M r c u i ≠ 0 ∨ rim M'ᵀ c' r' v j ≠ 0)

def Bank (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ)
    (χ : σ → ℝ) (f : σ → Ω) (W : SqR Ω) (a : ℝ) :=
  ∀ u v i j, i ∈ Set.range c → j ∈ Set.range r' → ByRim M M' r c r' c' u v i j →
    (χ i = 0 → |island M' r' c' i j| ≤ a * W (f u) (f v)) ∧
    (χ j = 0 → |island M r c i j| ≤ a * W (f u) (f v)) ∧
    ∀ x y, wall M M' χ x y ≠ 0 →
      |island M r c i x| * |island M' r' c' y j| ≤
        a * (W (f u) (f x) * W (f x) (f v))

theorem guarded {z x : ℝ} (ha : 0 ≤ a) (hz : z = 0 ∨ z = 1)
    (hx : z = 0 → |x| ≤ a) : |(1-z) * x| ≤ a := by
  rcases hz with rfl|rfl
  · rw [sub_zero,one_mul]
    exact hx rfl
  rw [sub_self,zero_mul,abs_zero]
  exact ha

def bankPrice (a b C : ℝ) := 2*a + a*b*C

theorem Bank.facing (h : Cover M M' r c r' c' χ)
    (h₀ : (M.submatrix r c).det ≠ 0) (h₁ : (M'.submatrix r' c').det ≠ 0)
    (g : Profile W C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ i, χ i = 0 ∨ χ i = 1)
    (hw : ∀ z, rowBill F₀ f z ≤ b) (hk : Bank M M' r c r' c' χ f W a) :
    Facing M M' r c r' c' f W (bankPrice a b C) := by
  intro u v i j hi hj hu hv he
  obtain ⟨h₂,h₃,h₄⟩ := hk u v i j hi hj ⟨hu,hv,he⟩
  have hh : |(D₀ * F₀ * D₁) i j| ≤ a*b*C*W (f u) (f v) :=
    focus (r := id) (c' := id) (G := D₀) (K := D₁) (x := i) (y := j)
      Function.injective_id Function.injective_id g hw ha hb (f u) (f v) h₄
  have hn := mul_nonneg ha (g.nn.pos (f u) (f v))
  rw [h.wall_entry h₀ h₁,mul_comm _ (1-χ j)]
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add (guarded hn (hc i) h₂) (guarded hn (hc j) h₃))) hh).trans_eq ?_)
  unfold bankPrice
  ring

end AH.Wick.Patch
