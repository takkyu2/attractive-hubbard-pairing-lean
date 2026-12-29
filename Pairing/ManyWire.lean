module

public import Pairing.Events
public import Pairing.AbsoluteWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separate the jumps at arbitrary sets of prescribed times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wire.Many
open Records

variable {n : ℕ} {X I W : Type} [Fintype X] [Fintype W] [Fintype I] [AddCommGroup X]
  (M : Finset (Coord n)) (A : Coord n → Op X) (δ : I → X) (t U μ β u : ℝ)

def separate (k : Coord n) (a : Mark X) (l : Label X I) : Op X :=
  if k ∈ M then (if a = none ∧ l = none then A k else 0)
  else dust δ t U μ β u a l

def place (S : Mark X → Op X) (k : Coord n) (a : Mark X) : Op X :=
  if k ∈ M then (if a = none then A k else 0) else S a

def collect := place M A (ordinary δ t U μ β u)

theorem separate_sum (k : Coord n) (a : Mark X) :
    ∑ l, separate M A δ t U μ β u k a l = collect M A δ t U μ β u k a := by
  by_cases he : k ∈ M
  · cases a <;> simp [separate,collect,place,he]
  simp only [separate,collect,place,ite_eq_right he,dust_sum]

def contribution (R : Tape n X) (ω : History n X I) :=
  ∏ k, separate M A δ t U μ β u k (R k) (ω.2 k) (ω.1 (k-1)) (ω.1 k)

theorem contribution_sum (R : Tape n X) :
    ∑ ω, contribution M A δ t U μ β u R ω =
      (cycleProd (fun k => collect M A δ t U μ β u k (R k))).trace := by
  rw [Fintype.sum_prod_type,cycle_trace]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [← separate_sum,Matrix.sum_apply]
  rw [Fintype.prod_sum]
  rfl

section
variable {M A δ t U μ β u} {R : Tape n X} {ω : History n X I} {r : Rays n X W}
  (h : contribution M A δ t U μ β u R ω ≠ 0)

include h
omit [Fintype W] [Fintype I] in
theorem recorded (e : Setup r M) (hc : ∀ k ∈ M, ∀ z, Shift (spin z) (A k) (delta r (k,z))) :
    Flow r M δ ω.2 ω.1 := by
  have hl (k : Coord n) := prod_ne_zero_iff.mp h k (mem_univ _)
  have hf (k : Coord n) (hk : k ∈ M) : R k = none ∧ ω.2 k = none := by
    have ht := hl k
    by_contra hn
    simp [separate,hk,hn] at ht
  refine ⟨e,fun k hk => (hf k hk).2,?_,?_,?_⟩
  · intro k hk z
    have ht := hl k
    rw [separate,ite_eq_left hk,ite_eq_left (hf k hk)] at ht
    exact hc k hk z _ _ ht
  · intro k hk ha z
    have ht := hl k
    rw [separate,ite_eq_right hk,ha] at ht
    exact (sub_eq_zero.mp (dust_shift δ t U μ β u z (R k) _ _ ht)).symm
  intro k x j ha z
  have ht := hl k
  have hk : k ∉ M := by intro hd; rw [(hf k hd).2] at ha; contradiction
  rw [separate,ite_eq_right hk,ha] at ht
  rcases hk' : R k with _|p
  · rw [hk',dust,gate,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at ht
    exact jump_spin δ x z j _ _ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2).2
  simp [hk',dust] at ht
end

variable (F : Finset (Edge n X I W))

def fragment (k : Coord n) (a : Mark X) : Op X :=
  mask (marked F (k-1)) * (∑ l, if allowed F k l then separate M A δ t U μ β u k a l else 0) *
    mask (marked F k)

omit [Fintype W] in
theorem fragment_entry (k : Coord n) (a : Mark X) (x y : Fock X) :
    fragment M A δ t U μ β u F k a x y = ∑ l,
      if fixedSpin (marked F (k-1)) x ∧ fixedSpin (marked F k) y ∧ allowed F k l
      then separate M A δ t U μ β u k a l x y else 0 := by
  rw [fragment,mask,mask,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sum_apply,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all

theorem fragment_sum (R : Tape n X) :
    partialSum (sel (W := W)) (contribution M A δ t U μ β u R) F =
      (cycleProd (fun k => fragment M A δ t U μ β u F k (R k))).trace := by
  rw [partialSum,Fintype.sum_prod_type,cycle_trace]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [fragment_entry]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_ite_zero]
  split
  · rw [ite_eq_left ((compatible F (f,α)).mp (by assumption))]; rfl
  rw [ite_eq_right (mt (compatible F (f,α)).mpr (by assumption))]

variable {F M A δ t U μ β u} {ω : History n X I} (hw : F ⊆ sel ω)

omit [Fintype W] in
theorem unforced_fragment (k : Coord n) (hu : ¬ forced F k) :
    fragment M A δ t U μ β u F k = fun i =>
      mask (marked F (k-1)) * collect M A δ t U μ β u k i * mask (marked F k) := by
  have he (l : Label X I) : allowed F k l := fun x j hj => False.elim (hu ⟨x,j,hj⟩)
  funext i
  simp only [fragment,ite_eq_left (he _),separate_sum]

include hw
theorem forced_fragment (k : Coord n) (x : X) (j : Move I) (hx : sideway (k,x) j ∈ F) :
    fragment M A δ t U μ β u F k = fun i =>
      mask (marked F (k-1)) * separate M A δ t U μ β u k i (some (x,j)) *
      mask (marked F k) := by
  have he : allowed F k (some (x,j)) := by
    intro y l hy
    rw [unique_move hw k x j hx hy]
  funext i
  rw [fragment,sum_eq_single_of_mem (some (x,j)) (mem_univ _),ite_eq_left he]
  intro l _ hl
  exact ite_eq_right fun hu => hl (hu _ _ hx)

end AH.Wire.Many
