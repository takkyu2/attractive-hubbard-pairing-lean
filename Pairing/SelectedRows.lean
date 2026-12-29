module

public import Pairing.Wick
import Mathlib.Tactic.Ring

/-! # A determinant multilinear in the selected transfer rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick

variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))

def selection := S.orderEmbOfFin rfl

theorem mem_selection (i : Fin n) : i ∈ Set.range (selection S) ↔ i ∈ S := by
  rw [selection,S.range_orderEmbOfFin rfl]; rfl

def chooseRows : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ S then K i j else (1 : Matrix (Fin n) (Fin n) ℝ) i j

theorem selected_det :
    (chooseRows K S).det = (K.submatrix (selection S) (selection S)).det := by
  let e := Equiv.sumCompl (fun i => i ∈ S)
  let M := (chooseRows K S).submatrix e e
  have h₁ : M.toBlocks₁₁ = K.submatrix (fun i : ↥S => i.1) (fun i : ↥S => i.1) := by
    ext i j
    change (if i.val ∈ S then K i.val j.val else _) = K i.val j.val
    exact ite_eq_left i.property
  have h₂ : M.toBlocks₂₁ = 0 := by
    ext i j
    change (if i.val ∈ S then K i.val j.val else (1 : Matrix (Fin n) (Fin n) ℝ) i.val j.val) = 0
    rw [ite_eq_right i.property,Matrix.one_apply,ite_eq_right]
    exact fun h => i.property (h.symm ▸ j.property)
  have h₃ : M.toBlocks₂₂ = 1 := by
    ext i j
    change (if i.val ∈ S then K i.val j.val else (1 : Matrix (Fin n) (Fin n) ℝ) i.val j.val) = _
    simp only [ite_eq_right i.property,Matrix.one_apply,Subtype.val_inj]
  rw [← Matrix.det_submatrix_equiv_self e]
  change M.det = _
  rw [← Matrix.fromBlocks_toBlocks M,h₁,h₂,h₃,
    Matrix.det_fromBlocks_zero₂₁,det_one,mul_one,
    ← Matrix.det_submatrix_equiv_self (S.orderIsoOfFin rfl).toEquiv]
  rfl

def pencil (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => a i*(1 : Matrix (Fin n) (Fin n) ℝ) i j + b i*K i j

def picked (S : Finset (Fin n)) (a b : ℝ) (i : Fin n) : ℝ := if i ∈ S then a else b

theorem selected_pencil :
    pencil K (picked S 0 1) (picked S 1 0) = chooseRows K S := by
  ext i j
  by_cases h : i ∈ S <;> simp [pencil,chooseRows,picked,h]

theorem det_row (a b : Fin n → ℝ) (i : Fin n) :
    (pencil K a b).det =
      a i * (pencil K (Function.update a i 1) (Function.update b i 0)).det +
      b i * (pencil K (Function.update a i 0) (Function.update b i 1)).det := by
  let M := pencil K a b
  let E := (1 : Matrix (Fin n) (Fin n) ℝ)
  have h : M i = a i • E i + b i • K i := by ext j; rfl
  have h₁ : M.updateRow i (E i) = pencil K (Function.update a i 1) (Function.update b i 0) := by
    ext j k
    by_cases e : j = i <;> simp [M,pencil,Matrix.updateRow_apply,e,E]
  have h₂ : M.updateRow i (K i) = pencil K (Function.update a i 0) (Function.update b i 1) := by
    ext j k
    by_cases e : j = i <;> simp [M,pencil,Matrix.updateRow_apply,e]
  change M.det = _
  rw [← Matrix.updateRow_eq_self M i,h,det_updateRow_add,det_updateRow_smul,det_updateRow_smul,h₁,h₂]

end AH.Wick
