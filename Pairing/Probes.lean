module

public import Pairing.ManyLimit
public import Pairing.Wick
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inserting paired sets of single-colour creation and annihilation operators -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wick
open Wire Wire.Many Records

variable {n k : ℕ} {X : Type} [Fintype X] (v w : Fin k → Fin (side n))
  (x y : Fin k → X) (F : Fin (side n) → Single X)

def times (S : Finset (Fin (side n))) : Finset (Coord n) := S.image (zIndex n)
def layer (k : Coord n) : Op X := F ((zIndex n).symm k) ⊗ₖ 1
def rays : Rays n X (Fin k) := ⟨zIndex n ∘ v,zIndex n ∘ w,x,y⟩
def radius (X : Type) [Fintype X] : ℝ := 1+∑ z : X, (‖(c false z)ᵀ‖+‖c false z‖)

theorem radius_one : 1 ≤ radius X := le_add_of_nonneg_right (by positivity)

theorem mem_times {S : Finset (Fin (side n))} {j : Coord n} :
    j ∈ times S ↔ (zIndex n).symm j ∈ S := by
  simp [times,← Equiv.eq_symm_apply]

theorem times_card (S : Finset (Fin (side n))) : (times S).card = S.card :=
  card_image_of_injective _ (zIndex n).injective

variable {v w x y F} (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ i j, v i ≠ w j)
  (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ i, F (w i) = f (y i))

omit [Fintype X] in
include hv hw hd in
theorem setup (x y : Fin k → X) : Setup (rays v w x y) (times (slots v ∪ slots w)) := by
  refine ⟨fun i => mem_image_of_mem _ (mem_union_left _ (slot_mem v i)),
    fun i => mem_image_of_mem _ (mem_union_right _ (slot_mem w i)),?_,?_,?_⟩
  · exact fun i j h => hv.injective ((zIndex n).injective (congrArg Prod.fst h))
  · exact fun i j h => hw.injective ((zIndex n).injective (congrArg Prod.fst h))
  exact fun i j h => hd i j ((zIndex n).injective (congrArg Prod.fst h))

omit [Fintype X] in
theorem ind (x : Fin k → X) (z : X) (i : Fin k) {v : Fin k → Fin (side n)} (hv : StrictMono v) :
    indicator (fun j => (zIndex n (v j),x j)) (zIndex n (v i),z) = Wire.pin z (x i) := by
  have h : (zIndex n (v i),z) ∈ Set.range (fun j => (zIndex n (v j),x j)) ↔ x i = z := by
    constructor
    · rintro ⟨j,hj⟩
      rw [hv.injective ((zIndex n).injective (congrArg Prod.fst hj))] at hj
      exact congrArg Prod.snd hj
    exact fun he => ⟨i,Prod.ext rfl he⟩
  simp only [indicator,Wire.pin,h]

omit [Fintype X] in
theorem no_ind (y : Fin k → X) (z : X) (i : Fin k) {v w : Fin k → Fin (side n)}
    (hd : ∀ i j, v i ≠ w j) :
    indicator (fun j => (zIndex n (w j),y j)) (zIndex n (v i),z) = 0 := by
  rw [indicator,ite_eq_right]
  rintro ⟨j,hj⟩
  exact hd i j ((zIndex n).injective (congrArg Prod.fst hj.symm))

include hv hw hd hf hg in
theorem probes (k₀ : Coord n) (hk : k₀ ∈ times (slots v ∪ slots w)) :
    (‖layer F k₀‖ ≤ radius X) ∧ UnitCross (layer F k₀) ∧
      ∀ z, Shift (spin z) (layer F k₀) (delta (rays v w x y) (k₀,z)) := by
  have hb (z : X) : ‖(c false z)ᵀ‖+‖c false z‖ ≤ radius X :=
    le_trans (single_le_sum (f := fun z => ‖(c false z)ᵀ‖+‖c false z‖)
      (fun _ _ => by positivity) (mem_univ z)) (le_add_of_nonneg_left zero_le_one)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have he : layer F (zIndex n (v j)) = (c false (x j))ᵀ := by
      simp [layer,hf,c,kron_t]
    rw [he]
    refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hb _),?_,fun z => ?_⟩
    · simp only [c,Bool.false_eq_true,↓reduceIte,kron_t,transpose_one]
      exact unit_atom (f_bound _).transp (unit_bound _)
    change Shift _ _ (indicator (fun j => (zIndex n (v j),x j)) _ -
      indicator (fun j => (zIndex n (w j),y j)) _)
    rw [ind x z j hv,no_ind y z j hd,sub_zero]
    simpa [sign] using (spin_c z false (x j)).transpose
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have he : layer F (zIndex n (w j)) = c false (y j) := by simp [layer,hg,c]
  rw [he]
  refine ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans (hb _),
    unit_atom (f_bound _ ) (unit_bound _),fun z => ?_⟩
  change Shift _ _ (indicator (fun j => (zIndex n (v j),x j)) _ -
    indicator (fun j => (zIndex n (w j),y j)) _)
  rw [ind y z j hw,no_ind x z j (fun i l => (hd l i).symm),zero_sub]
  simpa [sign] using spin_c z false (y j)

end AH.Wick
