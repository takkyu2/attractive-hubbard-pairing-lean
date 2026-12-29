module

public import Pairing.TransitionSign
public import Pairing.Polarization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # A common bond expansion for all three kinetic coefficients -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Strong

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X] (δ : I → X) (i : I)

def direction (i : I) (e : Arc X I) : ℝ :=
  if e.1.2 = i then (if e.2 then 1 else -1) else 0

def band (w : Arc X I → ℝ) := ∑ e, w e • edge δ e
def motion := band δ (fun _ => 1)
def drift := band δ (direction i)
def along := band δ (fun e => direction i e ^ 2)
def arrows := ∑ x, transfer (x + δ i) x

theorem motion_eq : motion δ = ∑ e, edge δ e := by simp [motion,band]

theorem drift_eq : drift δ i = (arrows δ i)ᵀ - arrows δ i := by
  simp only [drift,band,Fintype.sum_prod_type,Fintype.sum_bool,direction,edge,dst,src,
    Bool.false_eq_true,ite_false,ite_true,ite_smul,zero_smul,neg_one_smul,one_smul,
    sum_add_distrib,sum_ite_eq',mem_univ,arrows,transpose_sum,transfer,transpose_mul,
    transpose_transpose,sum_neg_distrib,sub_eq_add_neg]

theorem along_eq : along δ i = arrows δ i + (arrows δ i)ᵀ := by
  simp only [along,band,Fintype.sum_prod_type,Fintype.sum_bool,direction,edge,dst,src,
    Bool.false_eq_true,ite_false,ite_true,ite_pow,one_pow,neg_sq,zero_pow (by decide : 2 ≠ 0),
    ite_smul,zero_smul,one_smul,sum_add_distrib,sum_ite_eq',mem_univ,arrows,transpose_sum,
    transfer,transpose_mul,transpose_transpose]
  rw [add_comm]

theorem motion_symm : (motion δ)ᵀ = motion δ := by
  rw [motion_eq,transpose_sum,← sum_rev]
  simp only [edge,dst_rev,src_rev,transfer,transpose_mul,transpose_transpose]

theorem drift_skew : (drift δ i)ᵀ = -drift δ i := by
  rw [drift_eq,transpose_sub,transpose_transpose,neg_sub]

theorem along_symm : (along δ i)ᵀ = along δ i := by
  rw [along_eq,transpose_add,transpose_transpose,add_comm]

theorem kinetic_eq : kinetic δ = two 1 (motion δ) := by
  simp only [kinetic,two,motion_eq,edge,hop_up,hop_down,sum_add_distrib,
    one_smul,← sum_kron,← kron_sum]

theorem current_eq (t : ℝ) (p : Bool) : current δ t i p = t • two (sign p) (drift δ i) := by
  have hf : forward δ t i false = t • (arrows δ i ⊗ₖ (1 : Single X)) := by
    simp only [forward,arrows,hop_up,← sum_kron]
  have hg : forward δ t i true = t • ((1 : Single X) ⊗ₖ arrows δ i) := by
    simp only [forward,arrows,hop_down,← kron_sum]
  ext ⟨a,b⟩ ⟨c,d⟩
  cases p <;>
    simp only [current,skew,hf,hg,two,drift_eq,sign,transpose_smul,kron_t,transpose_one,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,
      Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem dia_eq (t : ℝ) : dia δ t i = t • two 1 (along δ i) := by
  simp only [dia,forward,hop_up,hop_down,← sum_kron,← kron_sum,kron_t,transpose_smul,
    transpose_one,two,one_smul,along_eq,arrows,add_kronecker,kronecker_add,smul_add]

variable {δ} (hs : Simple δ)
include hs

theorem short_band (w : Arc X I → ℝ) : Short (band δ w) := by
  intro a b h
  by_contra he
  apply h
  rw [band,Matrix.sum_apply]
  apply sum_eq_zero
  intro l _
  have hn : edge δ l a b = 0 := by
    by_contra hh
    exact he (transfer_count (arc_distinct hs l) hh)
  rw [Matrix.smul_apply,hn,smul_zero]

theorem band_single {e : Arc X I} {a b : Bits X} (he : edge δ e a b ≠ 0)
    (w : Arc X I → ℝ) : band δ w a b = w e * edge δ e a b := by
  rw [band,Matrix.sum_apply,sum_eq_single_of_mem e (mem_univ _),Matrix.smul_apply,smul_eq_mul]
  intro j _ hj
  rw [Matrix.smul_apply,show edge δ j a b = 0 by
    by_contra hn; exact hj (sole hs hn he),smul_zero]

theorem quadratic (a b : Bits X) :
    motion δ a b * along δ i a b = drift δ i a b ^ 2 := by
  by_cases h : ∃ e, edge δ e a b ≠ 0
  · obtain ⟨e,he⟩ := h
    simp only [motion,along,drift,band_single hs he]
    ring
  push Not at h
  simp [motion,along,drift,band,Matrix.sum_apply,h]

theorem advance (x : X) :
    (motion δ (atom (x+δ i)) (atom x))^2 = 1 ∧
      drift δ i (atom (x+δ i)) (atom x) = -motion δ (atom (x+δ i)) (atom x) := by
  let l : Arc X I := ((x,i),false)
  have he : edge δ l (atom (x+δ i)) (atom x) ^ 2 = 1 :=
    transfer_atom (show x + δ i ≠ x by simpa using hs.nz i)
  have hp : edge δ l (atom (x+δ i)) (atom x) ≠ 0 := fun h => by simp [h] at he
  simp only [motion,drift,band_single hs hp,one_mul,he,true_and]
  simp [direction,l]

end AH.Strong
