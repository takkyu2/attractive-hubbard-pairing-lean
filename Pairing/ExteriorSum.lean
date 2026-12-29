module

public import Pairing.ChartCut

/-! # The crossing average depends on the original record only -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ : Type}
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ}
  [Fintype ι]

def exposure (M : SqR σ) (r c : ι → σ) (u : σ) :=
  if u ∈ Set.range r then 0 else ∑ i, |M u (c i)|

theorem exp_nn (M : SqR σ) (r c : ι → σ) (u : σ) :
    0 ≤ exposure M r c u := by unfold exposure; split; exact le_rfl; exact sum_nonneg fun _ _ => abs_nonneg _

variable [Fintype τ]

theorem same_sum {f : σ → ℝ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (he : Set.range r = Set.range r') :
    ∑ i, f (r i) = ∑ j, f (r' j) := by
  have hh : univ.image r = univ.image r' := by ext; simpa [Set.mem_range] using Set.ext_iff.mp he _
  rw [← sum_image hr.injOn,hh,sum_image hr'.injOn]

theorem Cover.exposure_eq (h : Cover M M' r c r' c' χ) :
    exposure Mᵀ c r = exposure M'ᵀ c' r' := by
  funext u
  unfold exposure
  by_cases hu : u ∈ Set.range c
  · rw [ite_eq_left hu,ite_eq_left (h.cs ▸ hu)]
  rw [ite_eq_right hu,ite_eq_right (show u ∉ Set.range c' by rw [← h.cs]; exact hu)]
  simp only [Matrix.transpose_apply,h.cols _ hu]
  exact same_sum (f := fun x => |M' x u|) h.ri h.ri' h.rs

variable [Fintype κ] [Fintype σ]

omit [Fintype τ] in
theorem Chart.expand (e : Chart r v) (c : ι → σ) (M : SqR σ) (f : σ → ℝ) :
    ∑ i, leftSize (M.submatrix v c) i * f (v i) =
      ∑ x, exposure M r c x * f x := by
  refine Fintype.sum_of_injective v e.inj _ _ ?_ ?_
  · intro x hx
    have hr : x ∈ Set.range r := of_not_not fun hn => hx (e.into hn)
    rw [exposure,ite_eq_left hr,zero_mul]
  intro i
  rw [exposure,ite_eq_right (e.away i)]
  rfl

theorem Cover.tension_eq (h : Cover M M' r c r' c' χ)
    (e : Chart r v) (d' : Chart c' w) (Q : SqR σ) :
    tension (leftSize (M.submatrix v c)) (rightSize (M'.submatrix r' w)) (Q.submatrix w v) =
      tension (exposure M r c) (exposure Mᵀ c r) Q := by
  unfold tension
  rw [h.exposure_eq,← e.expand]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  exact d'.expand r' M'ᵀ (fun y => Q y (v i))

def burden [DecidableEq σ] (M : SqR σ) (r c : ι → σ) :=
  tension (exposure M r c) (exposure Mᵀ c r) (M⁻¹.map abs)

end AH.Wick.Patch
