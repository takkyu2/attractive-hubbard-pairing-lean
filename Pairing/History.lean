module

public import Pairing.Schedule
public import Pairing.CycleTrace
import Mathlib.Tactic.Linarith

/-! # Signed Euler histories with two marked time slices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire

variable {n : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W]

abbrev Label (X I : Type) := Option (X × Move I)
abbrev History (n : ℕ) (X I : Type) := Path n X × Schedule n X I

def sel (ω : History n X I) : Finset (Edge n X I W) := tracks (active ω.2) (current ω.1)

theorem sel_vert (ω : History n X I) (k : Coord n) (x : X) (s : Bool) :
    vert (k,x) s ∈ sel (W := W) ω ↔ spin x (ω.1 k) = sign s := by
  rw [sel,tracks,mem_union,mem_active,Finset.mem_filter]
  change False ∨ _ ∈ (univ : Finset (Edge n X I W)) ∧ spin x (ω.1 k) = sign s ↔ _
  simp

theorem sel_side (ω : History n X I) (k : Coord n) (x : X) (j : Move I) :
    sideway (k,x) j ∈ sel (W := W) ω ↔ ω.2 k = some (x,j) := by
  rw [sel,horizontal_mem (i := sideway _ _) trivial,mem_active]
  rfl

variable (r : Pins n X W) (A B : Op X)

structure Insertions : Prop where
  sink : ∀ z, Shift (spin z) A (indicator r.sink z)
  source : ∀ z, Shift (spin z) B (-indicator r.source z)
  left : Bound A 1
  right : Bound B 1

variable [AddCommGroup X] (δ : I → X) (t U μ h : ℝ)

def slice (k : Coord n) (l : Label X I) : Op X :=
  if k = r.first then (if l = none then A else 0)
  else if k = r.last then (if l = none then B else 0)
  else gate δ t U μ h l

def raw (k : Coord n) : Op X :=
  if k = r.first then A else if k = r.last then B else 1 + h • (-H δ t U μ)

omit [Fintype W] in
theorem slice_sum (k : Coord n) : ∑ l, slice r A B δ t U μ h k l = raw r A B δ t U μ h k := by
  by_cases hf : k = r.first
  · simp [slice,raw,hf]
  by_cases hl : k = r.last
  · simp [slice,raw,hl,r.sep.symm]
  simp only [slice,raw,ite_eq_right hf,ite_eq_right hl,gate_sum]

def weight (ω : History n X I) : ℝ :=
  ∏ k, slice r A B δ t U μ h k (ω.2 k) (ω.1 (k-1)) (ω.1 k)

omit [Fintype W] in
theorem sum_weight : ∑ ω, weight r A B δ t U μ h ω = (cycleProd (raw r A B δ t U μ h)).trace := by
  rw [Fintype.sum_prod_type,cycle_trace]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [← slice_sum, Matrix.sum_apply]
  rw [Fintype.prod_sum]
  rfl

variable {r A B δ t U μ h} (e : Insertions r A B) {ω : History n X I}
  (hw : weight r A B δ t U μ h ω ≠ 0)
include e hw
omit [Fintype I] [Fintype W] in
theorem rules : Rule r δ ω.2 ω.1 := by
  have hl (k : Coord n) := prod_ne_zero_iff.mp hw k (mem_univ _)
  have hi := hl r.first
  have hj := hl r.last
  simp only [slice,ite_true,ite_eq_right r.sep.symm] at hi hj
  have hf : ω.2 r.first = none := by
    by_contra hn; simp [hn] at hi
  have hg : ω.2 r.last = none := by
    by_contra hn; simp [hn] at hj
  rw [ite_eq_left hf] at hi
  rw [ite_eq_left hg] at hj
  refine ⟨hf,hg,fun z => e.sink z _ _ hi,?_,?_,?_⟩
  · intro z
    rw [← neg_sub,e.source z _ _ hj,neg_neg]
  · intro k hk hk' ha z
    have ht := hl k
    rw [slice,ite_eq_right hk,ite_eq_right hk',ha,gate] at ht
    exact (sub_eq_zero.mp (stay_shift z U μ h _ _ ht)).symm
  intro k x j ha z
  have ht := hl k
  have hk : k ≠ r.first := by rintro rfl; rw [hf] at ha; contradiction
  have hk' : k ≠ r.last := by rintro rfl; rw [hg] at ha; contradiction
  rw [slice,ite_eq_right hk,ite_eq_right hk',ha,gate,Matrix.smul_apply,smul_eq_mul] at ht
  exact jump_spin δ x z j _ _ (mul_ne_zero_iff.mp ht).2

theorem weight_valid (hs : Simple δ) : Valid (net r.rays δ) (initialSet n X I W) (sel ω) :=
  valid (traffic (rules e hw) hs)

end AH.Wire
