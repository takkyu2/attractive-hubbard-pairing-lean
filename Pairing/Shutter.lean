module

public import Pairing.Envelope
import Mathlib.Tactic.Ring

/-! # Split a mismatch projection, then remove forbidden common readings -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Records
open Wire

variable {X : Type} [Fintype X] (M : Sites X) (s : Bool)

def aim (s : Bool) (p : X × Bool) := (p.1,if s then p.2 else !p.2)

omit [Fintype X] in
theorem aim_aim (p : X × Bool) : aim s (aim s p) = p := by
  cases s <;> simp [aim]

def holds (M : Sites X) (s : Bool) (a : Bits X) : Prop :=
  ∀ p ∈ M, a p.1 = (aim s p).2

def shutter : Single X := diagonal fun a => if holds M s a then 1 else 0

def guard : Op X := shutter M s ⊗ₖ shutter M s

theorem shutter_sq : shutter M s * shutter M s = shutter M s := by
  rw [shutter,diagonal_mul_diagonal]
  congr 1
  funext a
  split <;> simp

theorem shutter_bound : Bound (shutter M s) 1 := by
  constructor <;> intro i <;> simp [shutter,diagonal_apply,apply_ite abs] <;> split <;> norm_num

theorem guard_bound : Bound (guard M s) 1 :=
  (shutter_bound M s).tensor (shutter_bound M s)

theorem guard_sq : guard M s * guard M s = guard M s := by
  rw [guard,← mul_kronecker_mul,shutter_sq]

theorem guard_symm : (guard M s).IsSymm := by
  have h : (shutter M s)ᵀ = shutter M s := diagonal_transpose _
  change (shutter M s)ᵀ ⊗ₖ (shutter M s)ᵀ = shutter M s ⊗ₖ shutter M s
  rw [h]

theorem spin_bits (a b : Bits X) (p : X × Bool) :
    spin p.1 (a,b) = sign p.2 ↔
      a p.1 = (aim false p).2 ∧ b p.1 = (aim true p).2 := by
  rcases p with ⟨x,r⟩
  rw [spin_at]
  cases r <;> cases h : a x <;> cases k : b x <;> norm_num [aim,h,k,sign]

theorem mask_split : mask M = shutter M false ⊗ₖ shutter M true := by
  have e (a b : Bits X) : fixedSpin M (a,b) ↔ holds M false a ∧ holds M true b := by
    simp only [fixedSpin,spin_bits,holds,forall_and]
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases ha : a = c
  · subst c
    by_cases hb : b = d
    · subst d
      simp only [mask,shutter,kronecker_apply,diagonal_apply_eq,e]
      split_ifs <;> norm_num <;> tauto
    simp [mask,shutter,hb]
  simp [mask,shutter,diagonal_apply,ha]

theorem cover_mask : Cover (mask M) (guard M false) (guard M true) := by
  rw [mask_split]
  exact .atom _ _

theorem pin_at (p : X × Bool) (a b : Bits X) :
    pin p a b = if a = b ∧ b p.1 = p.2 then 1 else 0 := by
  rcases p with ⟨x,r⟩
  by_cases h : a = b
  · subst b
    cases r <;> cases e : a x <;> simp [pin,e,occ]
  cases r <;> simp [pin,occ,h]

def support (M : Sites X) (s : Bool) := M.image (aim s)

omit [Fintype X] in
theorem supported (p : X × Bool) : p ∈ support M s ↔ aim s p ∈ M := by
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rwa [aim_aim]
  intro h
  exact mem_image.mpr ⟨_,h,aim_aim s p⟩

def readout (p : X × Bool) : Single X := shutter M s * pin p * shutter M s

theorem known {p : X × Bool} (hp : p ∈ support M s) : readout M s p = shutter M s := by
  rw [readout]
  suffices h : pin p * shutter M s = shutter M s by rw [mul_assoc,h,shutter_sq]
  ext a b
  rw [shutter,Matrix.mul_diagonal,pin_at,diagonal_apply]
  by_cases eq : a = b
  · subst a
    by_cases h : holds M s b
    · have he := h _ ((supported M s p).mp hp)
      rw [aim_aim] at he
      simp [show b p.1 = p.2 from he,h]
    simp [h]
  simp [eq]

theorem blocked {p : X × Bool} (hp : p ∈ support M (!s)) : readout M s p = 0 := by
  suffices h : pin p * shutter M s = 0 by rw [readout,mul_assoc,h,mul_zero]
  ext a b
  rw [shutter,Matrix.mul_diagonal,pin_at,Matrix.zero_apply]
  by_cases h : holds M s b
  · have he := h _ ((supported M (!s) p).mp hp)
    have hd : b p.1 ≠ p.2 := by cases s <;> simp [aim] at he <;> simp [he]
    simp [hd]
  simp [h]

def allowedRead (p : X × Bool) : Single X :=
  if p ∈ support M s then 0 else readout M s p

theorem read_cover (p : X × Bool) :
    Cover (mask M * (pin p ⊗ₖ pin p) * mask M)
      (allowedRead M false p ⊗ₖ allowedRead M false p)
      (allowedRead M true p ⊗ₖ allowedRead M true p) := by
  rw [mask_split,← mul_kronecker_mul,← mul_kronecker_mul]
  change Cover (readout M false p ⊗ₖ readout M true p) _ _
  suffices he : readout M false p ⊗ₖ readout M true p =
      allowedRead M false p ⊗ₖ allowedRead M true p by rw [he]; exact .atom _ _
  by_cases hf : p ∈ support M false
  · rw [blocked M true hf,kronecker_zero,show allowedRead M false p = 0 from ite_eq_left hf,zero_kronecker]
  by_cases ht : p ∈ support M true
  · rw [blocked M false ht,zero_kronecker,show allowedRead M true p = 0 from ite_eq_left ht,kronecker_zero]
  simp [allowedRead,hf,ht]

theorem read_sum :
    ∑ p : X × Bool, allowedRead M s p ⊗ₖ allowedRead M s p =
      guard M s * ((∑ p : X × Bool, pin p ⊗ₖ pin p) - (M.card:ℝ) • (1 : Op X)) * guard M s := by
  have ha : (support M s).card = M.card :=
    card_image_of_injective _ (Function.LeftInverse.injective (aim_aim s (X := X)))
  have he (p : X × Bool) :
      allowedRead M s p ⊗ₖ allowedRead M s p =
      guard M s * (pin p ⊗ₖ pin p) * guard M s -
        (if p ∈ support M s then guard M s else 0) := by
    simp only [guard,← mul_kronecker_mul,allowedRead]
    change _ = readout M s p ⊗ₖ readout M s p - _
    split
    · rw [known M s (p := p) (by assumption),zero_kronecker,sub_self]
    rw [sub_zero]
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,ha,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,guard_sq,
    Nat.cast_smul_eq_nsmul,Finset.mul_sum,Finset.sum_mul]

end AH.Records
