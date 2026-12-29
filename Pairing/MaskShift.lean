module

public import Pairing.Blanket
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Covering the indicator of a union by translated smooth profiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open Spectral Cell

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n)
  {S : Finset X}

def shift (S : Finset X) (v : X) := S.image (· + v)
theorem shift_card (S : Finset X) (v : X) : (shift S v).card = S.card :=
  card_image_of_injective _ (add_left_injective v)

omit [Fintype I] [Nonempty I] [NeZero n] [NeZero w] in
theorem covers_shift {v z x : X} :
    Covers g w (z+v) x → Covers g w z (x-v) := by
  rintro ⟨y,rfl⟩
  refine ⟨y,?_⟩
  rw [box,box]; abel

omit [Fintype I] [Nonempty I] [NeZero n] [NeZero w] in
theorem shift_separate (h : Separate g w S) (v : X) : Separate g w (shift S v) := by
  intro z hz y hy x hx hx'
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hz
  obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
  rw [h z' hz' y' hy' _ (covers_shift g hx) (covers_shift g hx')]

def slide (g : Grid δ n) (w : ℕ) (d : Box I 4) :=
  g.lay (step n w d) - g.lay (step n w (core I))

omit [NeZero n] in
theorem some_full (hw : 4*w ≤ n) {x z : X} (h : Covers g w z x) :
    ∃ d : Box I 4, sink g w (z+slide g w d) x = 1 := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨⟨d,u⟩,hy⟩ := (tiles I 4 w).surjective y
  change pack (d,u) = y at hy
  subst y
  have h' := full g hw (z+slide g w d) u
  rw [box_pack,slide,show z+(g.lay (step n w d)-g.lay (step n w (core I))) +
    g.lay (step n w (core I)) = z+g.lay (step n w d) by abel] at h'
  rw [box_pack]
  exact ⟨d,h'⟩

omit [NeZero n] in
theorem dominate_mask (hw : 4*w ≤ n) (hd : Fintype.card I ≤ 3) (S : Finset X) (x : X) :
    (Fintype.card (Box I 4):ℝ)*mask g w S x ≤
      ∑ d : Box I 4, ((64:ℝ) • blanket g w (shift S (slide g w d))) x := by
  simp only [Pi.smul_apply,smul_eq_mul,blanket,shift,
    sum_image (add_left_injective _).injOn,mask,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Box I 4)))]
  apply sum_le_sum
  intro z _
  have he (d : Box I 4) : 0 ≤ 64*(sink g w (z+slide g w d) x)^2 := by positivity
  split
  · obtain ⟨d,hh⟩ := some_full g hw ‹_›
    apply le_trans _ (single_le_sum (fun d _ => he d) (mem_univ d))
    rw [mul_one,hh,one_pow,mul_one]
    have hv : Fintype.card (Box I 4) = 4^Fintype.card I := by simp [Box]
    rw [hv,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hd).trans (by norm_num)
  rw [mul_zero]; exact sum_nonneg (fun d _ => he d)

end AH.Swarm
