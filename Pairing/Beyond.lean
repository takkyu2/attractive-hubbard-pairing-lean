module

public import Pairing.Located
import Mathlib.Tactic.Positivity

/-! # A many-label comparison statement on a fixed ambient grid -/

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
local notation "P₀" => Matrix.submatrix W e e

def Comparison (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ)
    (l p : α → σ → ℝ) (P : SqR α) (a H C : ℝ) :=
  M'.det ≠ 0 ∧
  |Real.log (M'.det^2/M.det^2) -
    Real.log ((M'.submatrix r' c').det^2/(M.submatrix r c).det^2)| ≤ 4*(a*(H*C)*Fintype.card α) ∧
  ∀ {η : Type} [Fintype η] [DecidableEq η], ∀ {d u : η → σ}, Chart r d → Chart c u →
    let Q := (M⁻¹.map abs).submatrix u d
    let L := Matrix.of fun i z => l z (d i)
    let R := Matrix.of fun z i => p z (u i)
    Controls ((M'⁻¹ - M⁻¹).submatrix u d) ((2:ℝ) • (Q * (coat L P R a * Q)))

set_option maxHeartbeats 450000 in
theorem Cover.at_boundary [Fintype κ] [DecidableEq κ] (h : Cover M M' r c r' c' χ)
    (h₁ : (M.submatrix r c).det ≠ 0) (h₂ : (M'.submatrix r' c').det ≠ 0) (hm : M.det ≠ 0)
    (g : Profile W C) (he : Function.Injective e)
    (hl : ∀ z i, 0 ≤ l z i) (hp : ∀ z i, 0 ≤ p z i)
    (hr : Tagged M r c f e l) (hc : Tagged Mᵀ c r f e p)
    (hg : Located M M' r c r' c' χ f W a) (hb : ∀ z, rowBill (wall M M' χ) f z ≤ b)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hh : 0 ≤ H)
    (ht : ∀ x y, tension (l y) (p x) (M⁻¹.map abs) ≤ H * W (e x) (e y))
    (hs : 2*(a*b*C*H*C^2) ≤ 1) (ev : Chart r v) (cw : Chart c w) :
    M'.det ≠ 0 ∧
    |Real.log (M'.det^2/M.det^2) -
      Real.log ((M'.submatrix r' c').det^2/(M.submatrix r c).det^2)| ≤
      4*(a*b*C*(H*C)*Fintype.card α) ∧
    let Q := (M⁻¹.map abs).submatrix w v
    let L := Matrix.of fun i z => l z (v i)
    let R := Matrix.of fun z i => p z (w i)
    Controls ((M'⁻¹ - M⁻¹).submatrix w v) ((2:ℝ) • (Q * (coat L P₀ R (a*b*C) * Q))) := by
  obtain ⟨d,hd,hd'⟩ := same_chart ev.inside h.ri' h.rs
  obtain ⟨u,hu,hu'⟩ := same_chart cw.inside h.ci' h.cs
  have ev' : Chart r' v := ⟨d,hd,fun i => (hd' i).trans (ev.outer i)⟩
  have cw' : Chart c' w := ⟨u,hu,fun i => (hu' i).trans (cw.outer i)⟩
  have hx := ev'.split cw' M'
  rw [← h.equal ev w] at hx
  have hy := access_restrict (W := P₀) ev.inj cw.inj hl hp
    (Controls.reflect (A := M⁻¹.map abs) fun _ _ => abs_nonneg _) hh ht
  have hq : Controls (outside M ev.equiv cw.equiv) ((M⁻¹.map abs).submatrix w v) := by
    rw [outside,ev.outer_eq,cw.outer_eq]
    exact fun _ _ => le_rfl
  have hn := g.cost
  obtain ⟨hR,hG,hB,_⟩ := hy.screen (g.part he) (ev.split cw M) hx h₁ h₂ hm
    (h.local_load h₁ h₂ g hl hp hr hc hg hb ha hb' ev cw) hq (by positivity) hs
  rw [outside,outside,ev.outer_eq,cw.outer_eq,ev'.outer_eq,cw'.outer_eq] at hB
  exact ⟨hR,hG,hB⟩

theorem Cover.compare_all (h : Cover M M' r c r' c' χ)
    (h₁ : (M.submatrix r c).det ≠ 0) (h₂ : (M'.submatrix r' c').det ≠ 0) (hm : M.det ≠ 0)
    (g : Profile W C) (he : Function.Injective e)
    (hl : ∀ z i, 0 ≤ l z i) (hp : ∀ z i, 0 ≤ p z i)
    (hr : Tagged M r c f e l) (hc : Tagged Mᵀ c r f e p)
    (hg : Located M M' r c r' c' χ f W a) (hb : ∀ z, rowBill (wall M M' χ) f z ≤ b)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hh : 0 ≤ H)
    (ht : ∀ x y, tension (l y) (p x) (M⁻¹.map abs) ≤ H * W (e x) (e y))
    (hs : 2*(a*b*C*H*C^2) ≤ 1) :
    Comparison M M' r c r' c' l p P₀ (a*b*C) H C := by
  obtain ⟨d,hd⟩ := complete h.ri
  obtain ⟨u,hu⟩ := complete h.ci
  obtain ⟨hR,hG,_⟩ := h.at_boundary h₁ h₂ hm g he hl hp hr hc hg hb ha hb' hh ht hs
    (v := d ∘ Sum.inr) (w := u ∘ Sum.inr) ⟨d,hd,fun _ => rfl⟩ ⟨u,hu,fun _ => rfl⟩
  refine ⟨hR,hG,?_⟩
  intro κ _ _ v w ev cw
  exact (h.at_boundary h₁ h₂ hm g he hl hp hr hc hg hb ha hb' hh ht hs ev cw).2.2

end AH.Wick.Patch
