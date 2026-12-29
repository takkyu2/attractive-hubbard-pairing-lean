module

public import Pairing.ForcedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forcing a family of rows via positive raisedLinks of increasing volume -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

open Filter Topology

variable {ι κ : Type} [Fintype κ] {u v : κ → ι}
  {M : SqR ι}

def raisedLinks (M : SqR ι) (u v : κ → ι) (s : ℝ) :=
  Matrix.of fun i j => M i j + ∑ k, if u k = i ∧ v k = j then s else 0

theorem links_only {i j : ι} {s : ℝ} (h : raisedLinks M u v s i j ≠ M i j) :
    ∃ k, u k = i ∧ v k = j := by
  by_contra he
  exact h (by simp [raisedLinks,show ∀ k, ¬(u k = i ∧ v k = j) from fun k hh => he ⟨k,hh⟩])

theorem links_at (hu : Function.Injective u) (M : SqR ι)
    (v : κ → ι) (s : ℝ) (k : κ) (j : ι) :
    raisedLinks M u v s (u k) j = M (u k) j + if v k = j then s else 0 := by
  simp [raisedLinks,hu.eq_iff,ite_and]

theorem links_out {i : ι} (h : ∀ k, u k ≠ i) (M : SqR ι) (v : κ → ι) (s : ℝ) (j : ι) :
    raisedLinks M u v s i j = M i j := by simp [raisedLinks,h]

theorem links_add (M H : SqR ι) (u v : κ → ι) (s : ℝ) :
    M + raisedLinks H u v s = raisedLinks (M+H) u v s := by
  ext i j
  simp only [raisedLinks,Matrix.add_apply,Matrix.of_apply,add_assoc]

variable [Fintype ι] [DecidableEq ι]

def wet (M : SqR ι) (u v : κ → ι) (t : ℝ) :=
  Matrix.of fun i j => if i ∈ Set.range u then t*M i j + force M u v i j else M i j

theorem dry (M : SqR ι) (u v : κ → ι) : wet M u v 0 = force M u v := by
  ext i j
  by_cases e : i ∈ Set.range u
  · simp only [wet,Matrix.of_apply,e,↓reduceIte,zero_mul,zero_add]
  simp only [wet,Matrix.of_apply,e,↓reduceIte,force_out M _ e]

theorem wet_eq (M : SqR ι) (hu : Function.Injective u) (v : κ → ι) {t : ℝ} (ht : 0 < t) :
    wet M u v t = diagonal (fun i => if i ∈ Set.range u then t else 1) * raisedLinks M u v t⁻¹ := by
  ext i j
  rw [diagonal_mul,wet,Matrix.of_apply]
  split
  · rename_i hi
    obtain ⟨k,rfl⟩ := hi
    rw [links_at hu,force_at M hu,mul_add]
    split <;> simp [ht.ne']
  rename_i hi
  rw [one_mul,links_out (fun k he => hi ⟨k,he⟩)]

theorem wet_det (M : SqR ι) (hu : Function.Injective u) (v : κ → ι) {t : ℝ} (ht : 0 < t) :
    (wet M u v t).det = t^Fintype.card κ * (raisedLinks M u v t⁻¹).det := by
  rw [wet_eq M hu _ ht,det_mul,det_diagonal,← prod_filter,prod_const]
  have hv : (univ.filter fun i => i ∈ Set.range u) = univ.image u := by
    ext i; simp
  rw [hv,card_image_of_injective _ hu,card_univ]

theorem force_limit (M : SqR ι) (hu : Function.Injective u) (v : κ → ι) :
    Tendsto (fun t : ℝ => t^Fintype.card κ * (raisedLinks M u v t⁻¹).det)
      (𝓝[>] 0) (𝓝 (force M u v).det) := by
  have hh (i j) : Continuous (fun t => wet M u v t i j) := by
    by_cases he : i ∈ Set.range u
    · simp only [wet,Matrix.of_apply,he,↓reduceIte]
      exact (continuous_id.mul continuous_const).add continuous_const
    simp only [wet,Matrix.of_apply,he,↓reduceIte]
    exact continuous_const
  have hc : Continuous (fun t => (wet M u v t).det) := by
    simp only [Matrix.det_apply']
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => hh _ _)
  rw [← dry M u v]
  apply hc.continuousAt.continuousWithinAt.tendsto.congr'
  exact eventually_mem_nhdsWithin.mono (fun _ ht => wet_det M hu v ht)

end AH.Wick.Clock
