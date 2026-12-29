module

public import Pairing.Rectified
import Mathlib.Tactic.Linarith

/-! # Signed Euler paths resolved by a common occupation record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Records
open Wire

variable {n : ℕ} {X I W : Type} [Fintype X] [Fintype W] [Fintype I] [AddCommGroup X]

abbrev Tape (n : ℕ) (X : Type) := Coord n → Mark X

variable (r : Wire.Pins n X W) (A B : Op X) (δ : I → X) (t U μ β u : ℝ)

def dust : Mark X → Label X I → Op X
  | none,l => factor0 X U β u • gate δ t 0 (μ+U/2) (u*β) l
  | some p,l => if l = none then (u*(β*U/2)) • (pin p ⊗ₖ pin p) else 0

theorem dust_sum (a : Mark X) :
    ∑ l, dust δ t U μ β u a l = ordinary δ t U μ β u a := by
  cases a with
  | none => simp only [dust,← Finset.smul_sum,gate_sum,ordinary,stepM]
  | some p => simp [dust,ordinary]

omit [Fintype I] in
theorem dust_shift (z : X) (a : Mark X) :
    Shift (spin z) (dust δ t U μ β u a none) 0 := by
  intro x y h
  rcases a with _|p
  · rw [dust,gate,Matrix.smul_apply,smul_eq_mul] at h
    exact stay_shift z _ _ _ _ _ (mul_ne_zero_iff.mp h).2
  rw [dust,ite_eq_left rfl,Matrix.smul_apply,smul_eq_mul,kronecker_apply,pin_at,pin_at] at h
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  have ha : x = y := Prod.ext
    (of_not_not fun he => hx (ite_eq_right (mt And.left he)))
    (of_not_not fun he => hy (ite_eq_right (mt And.left he)))
  rw [ha,sub_self]

def separate (k : Coord n) (a : Mark X) (l : Label X I) : Op X :=
  if k = r.first then (if a = none ∧ l = none then A else 0)
  else if k = r.last then (if a = none ∧ l = none then B else 0)
  else dust δ t U μ β u a l

def collect (k : Coord n) (a : Mark X) : Op X :=
  if k = r.first then (if a = none then A else 0)
  else if k = r.last then (if a = none then B else 0)
  else ordinary δ t U μ β u a

omit [Fintype W] in
theorem separate_sum (k : Coord n) (a : Mark X) :
    ∑ l, separate r A B δ t U μ β u k a l = collect r A B δ t U μ β u k a := by
  by_cases he : k = r.first
  · cases a <;> simp [separate,collect,he]
  by_cases hd : k = r.last
  · cases a <;> simp [separate,collect,hd]
  simp only [separate,collect,ite_eq_right he,ite_eq_right hd,dust_sum]

def contribution (R : Tape n X) (ω : History n X I) :=
  ∏ k, separate r A B δ t U μ β u k (R k) (ω.2 k) (ω.1 (k-1)) (ω.1 k)

omit [Fintype W] in
theorem contribution_sum (R : Tape n X) :
    ∑ ω, contribution r A B δ t U μ β u R ω =
      (cycleProd (fun k => collect r A B δ t U μ β u k (R k))).trace := by
  rw [Fintype.sum_prod_type,cycle_trace]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [← separate_sum,Matrix.sum_apply]
  rw [Fintype.prod_sum]
  rfl

section
variable {r A B δ t U μ β u} {R : Tape n X} {ω : History n X I}
  (e : Insertions r A B) (h : contribution r A B δ t U μ β u R ω ≠ 0)
include e h
omit [Fintype W] [Fintype I] in
theorem recorded_rule : Rule r δ ω.2 ω.1 := by
  have hl (k : Coord n) := prod_ne_zero_iff.mp h k (mem_univ _)
  have hi := hl r.first
  have hj := hl r.last
  simp only [separate,ite_true,ite_eq_right r.sep.symm] at hi hj
  have hf : R r.first = none ∧ ω.2 r.first = none := by
    by_contra hn; simp [hn] at hi
  have hg : R r.last = none ∧ ω.2 r.last = none := by
    by_contra hn; simp [hn] at hj
  rw [ite_eq_left hf] at hi
  rw [ite_eq_left hg] at hj
  refine ⟨hf.2,hg.2,fun z => e.sink z _ _ hi,?_,?_,?_⟩
  · intro z
    rw [← neg_sub,e.source z _ _ hj,neg_neg]
  · intro k hk hk' ha z
    have ht := hl k
    rw [separate,ite_eq_right hk,ite_eq_right hk',ha] at ht
    exact (sub_eq_zero.mp (dust_shift δ t U μ β u z (R k) _ _ ht)).symm
  intro k x j ha z
  have ht := hl k
  have hk : k ≠ r.first := by rintro rfl; rw [hf.2] at ha; contradiction
  have hk' : k ≠ r.last := by rintro rfl; rw [hg.2] at ha; contradiction
  rw [separate,ite_eq_right hk,ite_eq_right hk',ha] at ht
  rcases hk'' : R k with _|p
  · rw [hk'',dust,gate,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at ht
    exact jump_spin δ x z j _ _ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2).2
  simp [hk'',dust] at ht
end

variable (F : Finset (Edge n X I W))

def fragment (k : Coord n) (a : Mark X) : Op X :=
  mask (marked F (k-1)) * (∑ l, if allowed F k l then separate r A B δ t U μ β u k a l else 0) *
    mask (marked F k)

omit [Fintype W] in
theorem fragment_entry (k : Coord n) (a : Mark X) (x y : Fock X) :
    fragment r A B δ t U μ β u F k a x y = ∑ l,
      if fixedSpin (marked F (k-1)) x ∧ fixedSpin (marked F k) y ∧ allowed F k l
      then separate r A B δ t U μ β u k a l x y else 0 := by
  rw [fragment,mask,mask,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sum_apply,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all

theorem fragment_sum (R : Tape n X) :
    partialSum (sel (W := W)) (contribution r A B δ t U μ β u R) F =
      (cycleProd (fun k => fragment r A B δ t U μ β u F k (R k))).trace := by
  rw [partialSum,Fintype.sum_prod_type,cycle_trace]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [fragment_entry]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_ite_zero]
  split
  · rw [ite_eq_left ((compatible F (f,α)).mp (by assumption))]; rfl
  rw [ite_eq_right (mt (compatible F (f,α)).mpr (by assumption))]

end AH.Records
