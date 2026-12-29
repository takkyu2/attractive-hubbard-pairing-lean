module

public import Pairing.ExteriorSum
import Mathlib.Tactic.Positivity

/-! # Screening on a common spacetime grid with freely chosen interior labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ : Type}
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype σ] [DecidableEq σ]

def Stable (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (b : ℝ) :=
  M'.det ≠ 0 ∧
  |Real.log (M'.det^2/M.det^2) -
    Real.log ((M'.submatrix r' c').det^2/(M.submatrix r c).det^2)| ≤ 4 * (b * burden M r c) ∧
  ∀ i, i ∉ Set.range c → ∀ j, j ∉ Set.range r →
    |M'⁻¹ i j - M⁻¹ i j| ≤ 2*b*(∑ x, exposure M r c x * |M⁻¹ i x|)*
      (∑ y, exposure Mᵀ c r y * |M⁻¹ y j|)

def Attenuated (M M' : SqR σ) (r c : ι → σ) (r' c' : τ → σ) (χ : σ → ℝ) (m : ℝ) :=
  ∀ i, i ∉ Set.range r → ∀ j, j ∉ Set.range c → ∀ x y u z,
    M i (c x) ≠ 0 → M' (r' y) j ≠ 0 → wall M M' χ (r u) (c' z) ≠ 0 →
      |(M.submatrix r c)⁻¹ x u| * |(M'.submatrix r' c')⁻¹ z y| ≤ m

variable (h : Cover M M' r c r' c' χ)
  (ha : (M.submatrix r c).det ≠ 0) (ha' : (M'.submatrix r' c').det ≠ 0) (hm : M.det ≠ 0)
  {m b : ℝ} (hd : Attenuated M M' r c r' c' χ m)
  (hs : m * volume ((wall M M' χ).submatrix r c') ≤ b) (ht : 2 * (b * burden M r c) ≤ 1)

include h ha ha' hm hd hs ht

set_option maxHeartbeats 400000 in
theorem Cover.apply_chart [Fintype κ] [DecidableEq κ]
    (e : Chart r v) (d : Chart c w) (e' : Chart r' v) (d' : Chart c' w) :
    Stable M M' r c r' c' b := by
  have he := e'.split d' M'
  rw [← h.equal e w] at he
  have hp := flux_bound (M.submatrix r c) (M.submatrix r w) (M.submatrix v c)
    (M'.submatrix r' c') (M'.submatrix r' w) (M'.submatrix v c') (matchAt χ r r') (matchAt χ c c')
    ha ha' (h.left d) (h.right e) (m := m)
    (fun i j x y u z hx hy hu => hd _ (e.away i) _ (d.away j) x y u z hx hy
      (by rw [h.cut] at hu; exact hu))
  rw [h.cut] at hp
  have hb (i j) : veil (leftSize (M.submatrix v c)) (rightSize (M'.submatrix r' w))
      (m * volume ((wall M M' χ).submatrix r c')) i j ≤ veil (leftSize (M.submatrix v c)) (rightSize (M'.submatrix r' w)) b i j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (sum_nonneg fun _ _ => abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
  have hg : Controls (outside M e.equiv d.equiv) ((M⁻¹.map abs).submatrix w v) := by
    rw [outside,e.outer_eq,d.outer_eq]
    exact fun _ _ => le_rfl
  have hz := h.tension_eq e d' (M⁻¹.map abs)
  obtain ⟨hn,hh,ho⟩ := bounded (M.submatrix r c) (M.submatrix r w) (M.submatrix v c) (M.submatrix v w)
    (M'.submatrix r' c') (M'.submatrix r' w) (M'.submatrix v c') M M' e.equiv d.equiv e'.equiv d'.equiv (e.split d M) he
    ha ha' hm (leftSize (M.submatrix v c)) (rightSize (M'.submatrix r' w)) b
    (hp.mono hb) ((M⁻¹.map abs).submatrix w v) hg (by rw [hz]; exact ht)
  rw [hz] at hh
  refine ⟨hn,hh,?_⟩
  intro i hi j hj
  obtain ⟨x,rfl⟩ := d.into hi
  obtain ⟨y,rfl⟩ := e.into hj
  have hu := ho x y
  rw [outside,outside,e.outer_eq,d.outer_eq,e'.outer_eq,d'.outer_eq] at hu
  refine hu.trans_eq ?_
  rw [h.exposure_eq,← e.expand,← d'.expand]
  refine congrArg (fun a => 2*b*a*_) (sum_congr rfl fun z _ => ?_)
  exact mul_comm _ _

theorem Cover.stable : Stable M M' r c r' c' b := by
  obtain ⟨e,he⟩ := complete h.ri
  obtain ⟨d,hc⟩ := complete h.ci
  obtain ⟨e',he',hf⟩ := same_chart he h.ri' h.rs
  obtain ⟨d',hc',hg⟩ := same_chart hc h.ci' h.cs
  exact Cover.apply_chart (κ := Fin (Fintype.card σ - Fintype.card ι)) h ha ha' hm hd hs ht (v := e ∘ Sum.inr) (w := d ∘ Sum.inr)
    ⟨e,he,fun _ => rfl⟩ ⟨d,hc,fun _ => rfl⟩ ⟨e',he',hf⟩ ⟨d',hc',hg⟩

end AH.Wick.Patch
