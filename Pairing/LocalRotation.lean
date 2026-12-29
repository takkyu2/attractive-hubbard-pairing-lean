module

public import Pairing.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Local skew generators and disjoint commutation in the CAR algebra -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Rotation
open GibbsTrace

variable {X I : Type} [Fintype X]
variable {x y z : X} {D : Finset X} {A B : Op X}

def part (x y : X) := (1/2:ℝ) • ad (mismatch x) (link x y)

def Away (D : Finset X) (A : Op X) :=
  ∀ z ∉ D, ∀ s : Bool, Commute A (c s z) ∧ Commute A (c s z)ᵀ

theorem away_hop (hx : x ∈ D) (hy : y ∈ D) (r : Bool) : Away D (hop r x y) := by
  intro z hz s
  have h : z ≠ x := fun e => hz (e.symm ▸ hx)
  have h' : z ≠ y := fun e => hz (e.symm ▸ hy)
  have k : Commute (hop r y x) (c s z) := sub_eq_zero.mp ((hop_ad ..).trans (ite_eq_right (by simp [h'])))
  have t := congrArg Matrix.transpose k.eq
  rw [transpose_mul,transpose_mul,hop_t] at t
  exact ⟨sub_eq_zero.mp ((hop_ad ..).trans (ite_eq_right (by simp [h]))),t.symm⟩

theorem away_link (hx : x ∈ D) (hy : y ∈ D) : Away D (link x y) := by
  intro z hz s
  have h (r : Bool) := away_hop hx hy r z hz s
  have k (r : Bool) := away_hop hy hx r z hz s
  exact ⟨((h _).1.add_left (k _).1).add_left ((h _).1.add_left (k _).1),
    ((h _).2.add_left (k _).2).add_left ((h _).2.add_left (k _).2)⟩

theorem away_num (hx : x ∈ D) (s : Bool) : Away D (num s x) := away_hop hx hx s

theorem away_mismatch (hx : x ∈ D) : Away D (mismatch x) := by
  intro z hz s
  have h (r : Bool) := away_num hx r z hz s
  have k (r : Bool) : Commute (sing r x) (c s z) ∧ Commute (sing r x) (c s z)ᵀ :=
    ⟨(h r).1.mul_left ((Commute.one_left _).sub_left (h _).1),
      (h r).2.mul_left ((Commute.one_left _).sub_left (h _).2)⟩
  exact ⟨(k _).1.add_left (k _).1,(k _).2.add_left (k _).2⟩

theorem Away.ad (ha : Away D A) (hb : Away D B) : Away D (ad A B) := by
  intro z hz s
  have h := ha z hz s
  have k := hb z hz s
  exact ⟨(h.1.mul_left k.1).sub_left (k.1.mul_left h.1),
    (h.2.mul_left k.2).sub_left (k.2.mul_left h.2)⟩

theorem Away.mono (ha : Away D A) {E : Finset X} (he : D ⊆ E) : Away E A :=
  fun z hz => ha z (fun hv => hz (he hv))

theorem away_part (hx : x ∈ D) (hy : y ∈ D) : Away D (part x y) := by
  intro z hz s
  have h := ((away_mismatch hx).ad (away_link hx hy)) z hz s
  exact ⟨h.1.smul_left _,h.2.smul_left _⟩

theorem Away.comm (ha : Away D A) (hx : x ∉ D) (hy : y ∉ D) :
    Commute A (part x y) := by
  have h := ha x hx
  have k := ha y hy
  have hn (s : Bool) : Commute A (num s x) := (h s).2.mul_right (h s).1
  have hs (s : Bool) : Commute A (sing s x) :=
    (hn s).mul_right ((Commute.one_right _).sub_right (hn _))
  have hm : Commute A (mismatch x) := (hs _).add_right (hs _)
  have hj (s : Bool) : Commute A (jump s x y) :=
    ((h s).2.mul_right (k s).1).add_right ((k s).2.mul_right (h s).1)
  have hl : Commute A (link x y) := (hj _).add_right (hj _)
  exact ((hm.mul_right hl).sub_right (hl.mul_right hm)).smul_right _

theorem mismatch_bound (x : X) : Bound (mismatch x) 2 := by
  have h (s : Bool) : Bound (sing s x) 1 :=
    ((c_bound s x).transp.unit_mul (c_bound s x)).unit_mul (vacancy_bound ..)
  simpa only [mismatch,one_add_one_eq_two] using (h false).add (h true)

theorem part_bound (x y : X) : Bound (part x y) 8 := by
  have h := mismatch_bound x
  have k := link_bound x y
  exact (((h.mul k (by norm_num) (by norm_num)).sub
    (k.mul h (by norm_num) (by norm_num))).smul
      (by norm_num : (0:ℝ) ≤ 1/2)).mono (by norm_num)

theorem part_t (x y : X) : (part x y)ᵀ = -part x y := by
  rw [part,ad,transpose_smul,transpose_sub,transpose_mul,transpose_mul,mismatch_t,link_t,
    ← neg_sub,smul_neg]

variable [AddCommGroup X] [Fintype I] (δ : I → X)
def generator : Op X := ∑ a, part (dst δ a) (src δ a)
theorem generator_t : (generator δ)ᵀ = -generator δ := by
  simp only [generator,transpose_sum,part_t,sum_neg_distrib]

theorem generator_fan : generator δ = (1/2:ℝ) • (∑ x, ad (mismatch x) (fan δ x)) := by
  rw [generator,← sum_near δ part]
  simp only [fan,spokes,part,ad,Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib,
    ← Finset.smul_sum]

end AH.Rotation
