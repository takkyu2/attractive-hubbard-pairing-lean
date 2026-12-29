module

public import Pairing.BlockLaw
import Mathlib.Tactic.Ring

/-! # Regrouping arbitrary disjoint sets of offsets by swapping two samples -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tensor
open Function QXY.Ray


variable {I E Ω : Type} [Fintype E] {p : E → Ω → ℝ}
  {f g : (E → Ω) → ℝ} {S T : Finset E} {a b : ℝ}

theorem Pays.join (hp : Law p) (hf : Pays p f a) (hg : Pays p g b)
    (rf : Reads S f) (rg : Reads T g) (hd : Disjoint S T) :
    Pays p (fun x => f x * g x) (a*b) := by
  have hm := hf.total.mul hg.total (hf.total.summable.mul_of_nonneg hg.total.summable
    (fun x => mul_nonneg (hp.weight x) (hf.nn x))
    (fun y => mul_nonneg (hp.weight y) (hg.nn y)))
  have he : HasSum (fun w : (E → Ω) × (E → Ω) =>
      (den p w.1 * (f w.1 * g w.1)) * den p w.2) (a*b) := by
    refine ((swap T).hasSum_iff.mpr hm).congr_fun ?_
    rintro ⟨x,y⟩
    symm
    change den p (splice T y x) * f (splice T y x) * (den p (splice T x y) *
      g (splice T x y)) = den p x * (f x * g x) * den p y
    rw [rf (splice T y x) x (fun i hi => ite_eq_right (disjoint_left.mp hd hi)),
      rg (splice T x y) x (fun i hi => ite_eq_left hi),mul_mul_mul_comm,swap_den]
    ring
  refine ⟨fun x => mul_nonneg (hf.nn x) (hg.nn x), he.prod_fiberwise fun x => ?_⟩
  simpa only [mul_one] using! hp.mass.mul_left (den p x * (f x * g x))

theorem Pays.combine (hp : Law p) (U : Finset I) (F : I → (E → Ω) → ℝ)
    (w : I → ℝ) (R : I → Finset E)
    (hf : ∀ i ∈ U, Pays p (F i) (w i)) (hr : ∀ i ∈ U, Reads (R i) (F i))
    (hd : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (R i) (R j)) :
    Pays p (fun x => ∏ i ∈ U, F i x) (∏ i ∈ U, w i) := by
  induction U using Finset.induction_on with
  | empty => simpa using hp.unit
  | @insert i U hi ih =>
    have ht : U ⊆ insert i U := subset_insert _ _
    have hu := ih (fun j hj => hf j (ht hj)) (fun j hj => hr j (ht hj))
      (fun j hj k hk => hd j (ht hj) k (ht hk))
    simp only [prod_insert hi]
    refine Pays.join (T := U.biUnion R) hp (hf _ (mem_insert_self ..)) hu
      (hr _ (mem_insert_self ..)) ?_ ?_
    · intro x y h
      exact prod_congr rfl fun j hj => hr j (ht hj) x y fun e he =>
        h e (mem_biUnion.mpr ⟨j,hj,he⟩)
    refine disjoint_left.mpr fun e he h => ?_
    obtain ⟨j,hj,ht'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hd i (mem_insert_self ..) j (ht hj)
      (fun h' => hi (h'.symm ▸ hj))) he ht'

end AH.Tensor
