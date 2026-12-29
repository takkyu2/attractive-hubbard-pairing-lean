module

public import Pairing.FiberIntegral
import Mathlib.Tactic.Ring

/-! # A probe at any ordered pair of cut times, independent of all other probes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Wick

variable {n k : ℕ} {X : Type} [Fintype X]

theorem sort_times {v : Fin k → Fin n} (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (v ∘ σ) := by
  let S := univ.image v
  have hs : S.card = k := by rw [show S = _ from rfl,card_image_of_injective _ hv,card_univ,
    Fintype.card_fin]
  let w := S.orderEmbOfFin hs
  have he (i : Fin k) : ∃ j, v j = w i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (show w i ∈ S from S.orderEmbOfFin_mem hs i)
    exact ⟨j,hj⟩
  choose σ h using he
  have hi : Function.Injective σ := fun a b e => w.injective (by rw [← h,← h,e])
  exact ⟨Equiv.ofBijective σ ⟨hi,Finite.surjective_of_injective hi⟩,by
    change StrictMono (v ∘ σ)
    rw [show v ∘ σ = w from funext h]
    exact w.strictMono⟩

def source (v w : Fin n) (x y : X) (j : Fin n) :=
  if j = v then (f x)ᵀ else if j = w then f y else 1

def probe (P : Fin n → Single X) (v w : Fin n) (x y : X) :=
  (ordered P).trace⁻¹ * (Wick.swap v w *
    (ordered (fun j => P j * source v w x y j)).trace)

def probesMatrix (P : Fin n → Single X) (v w : Fin k → Fin n)
    (x y : Fin k → X) : SqR (Fin k) :=
  Matrix.of fun i j => probe P (v i) (w j) (x i) (y j)

theorem probe_empty (P F : Fin n → Single X) :
    Wick.amplitude P F ∅ = (ordered P).trace := by
  simp [Wick.amplitude,Wick.field]

theorem generated {v w : Fin k → Fin n} (hv : Function.Injective v)
    (hw : Function.Injective w) (hd : ∀ i j, v i ≠ w j) (x y : Fin k → X) :
    ∃ F : Fin n → Single X, (∀ i, F (v i) = (f (x i))ᵀ) ∧ (∀ j, F (w j) = f (y j)) := by
  refine ⟨fun j => (∑ i, if j = v i then (f (x i))ᵀ else 0) +
    ∑ i, if j = w i then f (y i) else 0,?_,?_⟩
  · intro i
    simp [hd,hv.eq_iff]
  intro i
  simp [hw.eq_iff,fun j => (hd j i).symm]

theorem probe_eq (P : Fin n → Single X) (v w : Fin k → Fin n)
    (x y : Fin k → X) {F : Fin n → Single X}
    (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ i, F (w i) = f (y i)) :
    (Wick.amplitude P F ∅)⁻¹ • entries P F v w = probesMatrix P v w x y := by
  ext i j
  rw [probe_empty]
  simp only [probesMatrix,probe,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    entries,Wick.amplitude]
  congr 5
  funext s
  by_cases h : s = v i
  · simp [source,Wick.field,h,hf]
  by_cases e : s = w j
  · subst s
    simp [source,Wick.field,h,hg]
  simp [Wick.field,source,h,e]

theorem minor_perm (P : Fin n → Single X) (v w : Fin k → Fin n) (x y : Fin k → X)
    (σ τ : Equiv.Perm (Fin k)) :
    |(probesMatrix P (v ∘ σ) (w ∘ τ) (x ∘ σ) (y ∘ τ)).det| =
      |(probesMatrix P v w x y).det| := by
  let D := probesMatrix P v w x y
  change |((D.submatrix σ id).submatrix id τ).det| = |D.det|
  rw [Fiber.det_perm,Matrix.det_permute,abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

end AH.Sweep
