module

public import Pairing.Neighborhood
public import Pairing.Blanket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integrated lower and upper weights of the ramp profile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Split Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w s : ℕ} [NeZero n] [NeZero w] [NeZero s] (g : Grid δ n)
  {t U ν M β : ℝ} {u : Arc X I → ℝ} {a : X → ℝ} {A : Op X}
local notation "d" => Fintype.card I
local notation "T" => deformed δ t U u a

def size (S : Finset X) (w dim : ℕ) (ρ : ℝ) := (S.card:ℝ)*ρ*(4*(w:ℝ))^dim

omit [Nonempty I] [NeZero n] in
theorem mask_sum (hw : 4*w ≤ n) (S : Finset X) (F : X → ℝ) :
    ∑ x, mask g w S x * F x = ∑ z ∈ S, Cell.mass g (4*w) F z := by
  simp only [mask,Finset.sum_mul,Covers]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  refine Eq.trans ?_ (Block.range_sum (box_inj g hw z) F)
  apply sum_congr rfl
  intro x _
  split <;> simp_all only [ite_true,ite_false,one_mul,zero_mul]

theorem plateau_sum (hw : 4*w ≤ n) (S : Finset X) (ha : A.IsSymm) (β : ℝ) :
    (∑ z ∈ S, Cell.mass g w (pop A β) (Seed.interior g w z)) ≤
      ∑ x, blanket g w S x * amount A β x := by
  simp only [blanket,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset X))]
  apply sum_le_sum
  intro z _
  apply (core_le g hw z ha β).trans
  have e : ev A β (content (box g (4*w) z) (sink g w z)) =
      ∑ x, (sink g w z x)^2 * pop A β x := by
    simp only [content,ev_sum,ev_smul]
    change (∑ y, (sink g w z (box g (4*w) z y))^2 * pop A β (box g (4*w) z y)) = _
    rw [← Block.range_sum (box_inj g hw z) (fun x => (sink g w z x)^2 * pop A β x)]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    rename_i hx
    rw [((smooth g hw z).out x hx).1]; ring
  rw [e]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (by linarith only [pair_amount ha β x,pop_nn ha β x]) (sq_nonneg _)

variable (hδ : Simple δ) (hd : Dilute (Fintype.card I) ν M) (hc : Region t U ν β)
  (hu : Mild ν u a)
include hδ hd hc hu
theorem cover_load (hw : Wide I w t U ν) (hn : 4*w ≤ n) (S : Finset X) :
    ∑ x, mask g w S x * load δ T β ν x ≤ 10^9*size S w d (ν*M) := by
  rw [mask_sum g hn]
  apply (sum_le_sum fun z _ => load_upper g hδ hd hc hu hw hn z).trans_eq
  rw [sum_const,nsmul_eq_mul,size]; ring

theorem cover_ceiling (hw : Wide I w t U ν) (hn : 4*w ≤ n) (S : Finset X) :
    ∑ x, blanket g w S x * amount T β x ≤ 10^9*size S w d (ν*M) := by
  apply le_trans _ (cover_load g hδ hd hc hu hw hn S)
  have ht := deformed_symm δ t U u a hu.rev_eq
  exact sum_le_sum fun x _ => mul_le_mul (blanket_val g hn _ x).2
    (dominates δ β ht hc.hν x).2.1 (Block.site_nn ht β x)
      ((blanket_val g hn _ x).1.trans (blanket_val g hn _ x).2)

theorem cover_floor (hf : Seed.Profiled I (4*s) ν M) (hs : Deep I s t U ν β)
    (hn : 4*(4*(4*s)) ≤ n) (S : Finset X) :
    size S (4*(4*s)) d (ν*M)/10^17 ≤
      ∑ x, blanket g (4*(4*s)) S x * amount T β x := by
  apply le_trans _ (plateau_sum g hn S (deformed_symm δ t U u a hu.rev_eq) β)
  have h₀ : d ≤ 3 := by have := hd.dim; omega
  apply le_trans _ (sum_le_sum fun z _ => Cell.lower g hδ hd.dim hd.norm hf hu hc hs
    (by omega) (Seed.interior g (4*(4*s)) z))
  rw [sum_const,nsmul_eq_mul,size]
  push_cast
  rw [mul_pow (4:ℝ) (4*(4*(s:ℝ)))]
  have h₁ : (4:ℝ)^d ≤ 100 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h₀).trans (by norm_num)
  have hv := hc.hν
  have hm := zero_lt_one.trans_le hd.norm
  linarith only [mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ (S.card:ℝ)*(ν*M)*(4*(4*(s:ℝ)))^d)]

end AH.Swarm
