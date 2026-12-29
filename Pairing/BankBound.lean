module

public import Pairing.BankGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Exponential gain on both the cutoff wall and either exposed end -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wick Wick.Patch GibbsTrace Wire Spectral Records Panel

variable {Y b x z : ℝ} {l m n s : ℕ}

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

variable [DecidableEq ι] [DecidableEq τ] [DecidableEq σ]
local notation "D₀" => island M r c
local notation "D₁" => island M' r' c'
local notation "Δ₀" => (D₁ - D₀)

variable {d : Ω → Ω → ℕ} {i j u v : σ}
local notation "P₁" => envelope d b

omit [Fintype σ] [Fintype Ω] in
theorem bank_bound (g : Geometry d) (hb : 256 ≤ b) (hy : 1024 ≤ Y) (h : Y ≤ b^16)
    (h₀ : Buffered M r c χ f d) (h₁ : Buffered M'ᵀ c' r' χ f d)
    (he : Abrupt M M' χ f d)
    (hp : Rapid D₀ f d b Y) (hp' : Rapid D₁ f d b Y) :
    Bank M M' r c r' c' χ f P₁ (1/Y^1500) := by
  intro u v i j _ _ hq
  obtain ⟨hu,hv,hz⟩ := buffer_ends g h₀ h₁ hq
  have h₂ := g.tri (f u) (f i) (f j)
  have h₃ := g.tri (f v) (f j) (f i)
  have h₄ := g.tri (f u) (f j) (f v)
  rw [g.swap (f j) (f i)] at h₃
  rw [g.swap (f j) (f v)] at h₄
  have hs : χ i = 0 ∨ χ j = 0 → 4090 ≤ d (f i) (f j) := by
    rintro (hi|hj)
    · have ht := hz i hi
      omega
    have ht := hz j hj
    omega
  refine ⟨fun hi => bank_one hb hy h (abs_nonneg _) (hp' i j) (hs (.inl hi)) (by omega),
    fun hj => bank_one hb hy h (abs_nonneg _) (hp i j) (hs (.inr hj)) (by omega),?_⟩
  intro x y hw
  obtain ⟨hh,hh'⟩ := he x y hw
  have h₅ := g.tri (f u) (f i) (f x)
  have h₆ := g.tri (f u) (f x) (f y)
  have h₇ := g.tri (f v) (f j) (f y)
  have h₈ := g.tri (f v) (f y) (f x)
  rw [g.swap (f j) (f y)] at h₇
  rw [g.swap (f y) (f x)] at h₈
  have hr : 4090 ≤ d (f i) (f x) + d (f y) (f j) := by
    rcases hh' with hx|hy'
    · have ht := hz x hx
      omega
    have ht := hz y hy'
    omega
  apply bank_two hb hy h (abs_nonneg _) (abs_nonneg _) (hp i x) (hp' y j) hr
  rw [g.swap (f x) (f v)]
  omega

omit [Fintype σ] [Fintype Ω] [DecidableEq σ] in
theorem rapid_delta (hb : 256 ≤ b) (hy : 1024 ≤ Y)
    (hp : Rapid D₀ f d b Y) (hp' : Rapid D₁ f d b Y) :
    Controls Δ₀ ((4*Y^163) • (Matrix.submatrix P₁ f f)) := by
  rw [show 4*Y^163 = 2*Y^163 + 2*Y^163 by ring,add_smul]
  exact (hp'.controls hb hy).sub (hp.controls hb hy)

end AH.Sweep.Beacon
