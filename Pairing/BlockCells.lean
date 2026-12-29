module

public import Pairing.BlockSum
import Mathlib.Tactic.Ring

/-! # Products of local payments on a subset of coordinates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tensor
open Function QXY.Ray


variable {I E Ω : Type} [Fintype E] {p : E → Ω → ℝ}
  {f g : (E → Ω) → ℝ} {S T : Finset E} {a b : ℝ}

theorem Pays.cells (hp : Law p) (S : Finset E) (F : E → Ω → ℝ)
    (w : E → ℝ) (hf : ∀ e ∈ S, Pays p (fun x => F e (x e)) (w e)) :
    Pays p (fun x => ∏ e ∈ S, F e (x e)) (∏ e ∈ S, w e) := by
  refine Pays.combine hp S (fun i x => F i (x i)) w (fun i => {i}) hf ?_ ?_
  · exact fun i _ x y h => congrArg _ (h i (mem_singleton_self _))
  exact fun i _ j _ h => disjoint_singleton.mpr h

theorem Pays.scale (h : Pays p f a) (hb : 0 ≤ b) :
    Pays p (fun x => b * f x) (b*a) := by
  refine ⟨fun x => mul_nonneg hb (h.nn x),(h.total.mul_left b).congr_fun fun x => ?_⟩
  exact mul_left_comm ..

omit [Fintype E] in
theorem Reads.cells (S : Finset E) (F : E → Ω → ℝ) :
    Reads S (fun x => ∏ e ∈ S, F e (x e)) :=
  fun _ _ h => prod_congr rfl fun i hi => congrArg _ (h i hi)

omit [Fintype E] in
theorem Reads.mul (hf : Reads S f) (hg : Reads T g) :
    Reads (S ∪ T) (fun x => f x * g x) := by
  intro x y h
  dsimp only
  rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
    hg x y (fun i hi => h i (mem_union_right _ hi))]

end AH.Tensor
