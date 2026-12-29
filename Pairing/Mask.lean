module

public import Pairing.History

/-! # Summing a partial history contracts projected transfer operators -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire

variable {n : ℕ} {X I W : Type} [Fintype X]

abbrev Sites (X : Type) := Finset (X × Bool)

def fixedSpin (M : Sites X) (a : Fock X) : Prop := ∀ p ∈ M, spin p.1 a = sign p.2
def mask (M : Sites X) : Op X := diagonal (fun a => if fixedSpin M a then (1:ℝ) else 0)

variable (F : Finset (Edge n X I W))
def marked (k : Coord n) : Sites X :=
  univ.filter fun p => vert (k,p.1) p.2 ∈ F
def allowed (k : Coord n) (l : Label X I) : Prop :=
  ∀ x j, sideway (k,x) j ∈ F → l = some (x,j)
def forced (k : Coord n) : Prop := ∃ x j, sideway (k,x) j ∈ F

theorem marked_mem (k : Coord n) (x : X) (s : Bool) :
    (x,s) ∈ marked F k ↔ vert (k,x) s ∈ F := by simp [marked]

variable [Fintype I] [Fintype W]

theorem compatible (ω : History n X I) :
    F ⊆ sel ω ↔ ∀ k ∈ (univ : Finset (Coord n)), fixedSpin (marked F (k-1)) (ω.1 (k-1)) ∧
      fixedSpin (marked F k) (ω.1 k) ∧ allowed F k (ω.2 k) := by
  constructor
  · intro h k _
    have he (l : Coord n) : fixedSpin (marked F l) (ω.1 l) := by
      rintro ⟨x,s⟩ hp
      exact (sel_vert ω l x s (W := W)).mp (h ((marked_mem F l x s).mp hp))
    exact ⟨he _,he _,fun x j hx => (sel_side ω k x j (W := W)).mp (h hx)⟩
  rintro h (⟨⟨k,x⟩,s⟩|⟨⟨k,x⟩,j⟩|i) hi
  · exact (sel_vert ..).mpr ((h k (mem_univ _)).2.1 (x,s) ((marked_mem F k x s).mpr hi))
  · exact (sel_side ..).mpr ((h k (mem_univ _)).2.2 x j hi)
  exact prescribed ω.2 ω.1 (jump_mem i)

variable (r : Pins n X W) (A B : Op X) [AddCommGroup X] (δ : I → X) (t U μ h : ℝ)

def cutSlice (k : Coord n) : Op X :=
  mask (marked F (k-1)) * (∑ l, if allowed F k l then slice r A B δ t U μ h k l else 0) *
    mask (marked F k)

omit [Fintype W] in
theorem cut_entry (k : Coord n) (a b : Fock X) :
    cutSlice F r A B δ t U μ h k a b = ∑ l,
      if fixedSpin (marked F (k-1)) a ∧ fixedSpin (marked F k) b ∧ allowed F k l
      then slice r A B δ t U μ h k l a b else 0 := by
  rw [cutSlice,mask,mask,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sum_apply,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all

theorem restricted_sum :
    partialSum (sel (W := W)) (weight r A B δ t U μ h) F =
      (cycleProd (cutSlice F r A B δ t U μ h)).trace := by
  rw [partialSum,Fintype.sum_prod_type,cycle_trace]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [cut_entry]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_ite_zero]
  split
  · rw [ite_eq_left ((compatible F (f,α)).mp (by assumption))]; rfl
  rw [ite_eq_right (mt (compatible F (f,α)).mpr (by assumption))]

end AH.Wire
