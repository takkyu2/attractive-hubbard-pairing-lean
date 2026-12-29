module

public import Pairing.Shapes
public import Pairing.Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Local trial profiles on the product presentation of a torus -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Seed
open Jastrow Spectral Cell

variable {X I : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X} {n s : ℕ} [NeZero n] [NeZero s] {ν M K : ℝ}

omit [Fintype I] in
theorem axis_simple (I : Type) (m : ℕ) (hm : 4 ≤ m) : Simple (@axis I m) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk,add_comm]
  exact simple_by_coord (n := k) (axis (k+4)) (fun i x => x i)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem shape_grid (g : Grid δ n) {f : X → X → ℝ} (h : Shape δ f ν M) :
    Shape (axis n) (fun y z => f (g.lay y) (g.lay z)) ν M := by
  refine ⟨⟨fun _ _ => h.pos ..,fun _ _ => h.le ..,
    fun _ _ => h.sym ..,fun _ => h.zero ..⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨D,hd,ha⟩ := h.sparse (g.lay x)
    refine ⟨D.image g.lay.symm,?_,by rwa [card_image_of_injective _ g.lay.symm.injective]⟩
    intro z hz
    exact hd _ (fun he => hz (mem_image.mpr ⟨g.lay z,he,g.lay.symm_apply_apply z⟩))
  · intro x i
    have he := h.grad (g.lay x) i
    rw [← Equiv.sum_comp g.lay.toEquiv] at he
    simpa only [map_add,g.along] using! he
  intro x i
  rw [map_add,g.along]
  exact h.near _ _

def Profiled (I : Type) [Fintype I] (m : ℕ) [NeZero m] (ν M : ℝ) :=
  ∃ f : Torus I m → Torus I m → ℝ, Shape (axis m) f (activity ν M) M

theorem profile2 (hn : 4 ≤ n) (hv : 0 < ν) (hv' : ν ≤ 1) (hk : 4 ≤ K)
    (hs : (K+1)^2 * ν ≤ 1) : Profiled Bool n ν (logCell K ν) := by
  obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hk'
  subst n
  obtain ⟨q,hq⟩ := hole_shape k hv hv' hk hs
  exact ⟨_,shape_grid (plane k) hq⟩

theorem profile3 (I : Type) [Fintype I] (n : ℕ) [NeZero n] (hv : ν ≤ 1) : Profiled I n ν 1 :=
  ⟨_,flat_shape _ hv⟩

variable [Nonempty I]
def taperFn (s : ℕ) [NeZero s] (y : Torus I (4*s)) := Real.sin (angle s y)

theorem taper_sum (hd : Fintype.card I ≤ 3) :
    (Fintype.card (Torus I (4*s)) : ℝ) ≤
      64 * ∑ y : Torus I (4*s), (taperFn s y)^2 := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  have he (y : Torus I s) : taperFn s (pack (core I,y)) = 1 := by
    have ht := full_depth (n := 4*s) le_rfl y
    have hh (x : Torus I (4*s)) : castBox (4*s) x = x := by funext i; simp [castBox]
    rw [hh] at ht
    rw [taperFn,angle,ht,show Real.pi/(2*s)*s = Real.pi/2 by field_simp,Real.sin_pi_div_two]
  have hb : (Fintype.card (Torus I s):ℝ) ≤
      ∑ y : Torus I (4*s), (taperFn s y)^2 := by
    rw [← Equiv.sum_comp (tiles I 4 s),Fintype.sum_prod_type]
    apply le_trans _ (single_le_sum (f := fun d : Box I 4 =>
      ∑ z : Torus I s, (taperFn s (tiles I 4 s (d,z)))^2) (fun _ _ =>
        sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ (core I)))
    simp [tiles,he]
  rw [torus_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  rw [torus_card,Nat.cast_pow] at hb
  have hh : (4:ℝ)^Fintype.card I ≤ 64 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hd).trans (by norm_num)
  exact mul_le_mul hh hb (by positivity) (by norm_num)

end AH.Seed
