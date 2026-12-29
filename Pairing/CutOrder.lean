module

public import Pairing.ForcedRows

/-! # The two-color weight is independent of the matching of forced rows to columns -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace


variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {u : κ → ι} {u' : τ → ι} {v : κ → ι} {v' : τ → ι}

theorem force_gram (M : SqR ι) (hu : Function.Injective u) (v : κ → ι) (i j : ι) :
    ((force M u v)ᵀ * force M u v) i j =
      ∑ a, (if v a = i then (1:ℝ) else 0) * (if v a = j then 1 else 0) +
      ∑ x ∈ univ.filter (fun x => x ∉ Set.range u), M x i * M x j := by
  rw [Matrix.mul_apply,← sum_filter_add_sum_filter_not univ (fun x => x ∈ Set.range u)]
  have he : univ.filter (fun x => x ∈ Set.range u) = univ.image u := by ext; simp
  rw [he,sum_image hu.injOn]
  simp only [Matrix.transpose_apply,force_at M hu]
  congr 1
  exact sum_congr rfl fun x hx => by rw [force_out M _ (mem_filter.mp hx).2,
    force_out M _ (mem_filter.mp hx).2]

theorem force_reorder [DecidableEq ι] (M : SqR ι)
    (hu : Function.Injective u) (hu' : Function.Injective u')
    (hr : Set.range u = Set.range u') (e : κ ≃ τ) (he : ∀ a, v a = v' (e a)) :
    (force M u v).det^2 = (force M u' v').det^2 := by
  have hg : (force M u v)ᵀ * force M u v = (force M u' v')ᵀ * force M u' v' := by
    ext i j
    rw [force_gram M hu,force_gram M hu']
    congr 1
    · exact Fintype.sum_equiv e _ _ fun a => by rw [he a]
    exact sum_congr (by ext a; simp only [mem_filter,hr]) (fun _ _ => rfl)
  simpa only [det_mul,det_transpose,sq] using congrArg Matrix.det hg

theorem force_pairing [DecidableEq ι] (M : SqR ι) (hu : Function.Injective u)
    (v : κ → ι) (e : Equiv.Perm κ) :
    (force M u (v ∘ e)).det^2 = (force M u v).det^2 :=
  force_reorder M hu hu rfl e (fun _ => rfl)

end AH.Wick.Clock
