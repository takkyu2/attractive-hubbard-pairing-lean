module

public import Pairing.Atypical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed atypical cells, with constants uniform on the cold half-line -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Swarm
open GibbsTrace Spectral Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w s : ℕ} [NeZero n] [NeZero w] [NeZero s] (g : Grid δ n)
  {t U ν M β ρ : ℝ} {S : Finset X}
local notation "d" => Fintype.card I
local notation "H₀" => H δ t U (chem d t U ν)
local notation "W" => (4*(4*s):ℕ)
local notation "B" => ρ*(4*(w:ℝ))^d

def atypical (g : Grid δ n) (w : ℕ) [NeZero w] (ρ : ℝ) (i : Fock X) (z : X) :=
  observed g w i z ≤ ρ*(4*(w:ℝ))^Fintype.card I/10^19 ∨
    10^12*(ρ*(4*(w:ℝ))^Fintype.card I) ≤ observed g w i z

structure Law (g : Grid δ n) (w : ℕ) [NeZero w] (ρ β : ℝ) (A : Op X) : Prop where
  plus : ∀ S, Separate g w S → mgf A β (mask g w S) ≤
    Real.exp (10^11 * size S w (Fintype.card I) ρ)
  minus : ∀ S, Separate g w S → mgf A β (-mask g w S) ≤
    Real.exp (-size S w (Fintype.card I) ρ/10^18)
  many : ∀ S, Separate g w S → prob A β (fun i => ∀ z ∈ S, atypical g w ρ i z) ≤
    Real.exp (-size S w (Fintype.card I) ρ/10^21)

omit [Nonempty I] [NeZero n] in
theorem deduce {A : Op X} (ha : A.IsSymm) (hw : 4*w ≤ n) (hb : 10^21 ≤ B)
    (hp : ∀ S, Separate g w S → mgf A β (mask g w S) ≤ Real.exp (10^11*size S w d ρ))
    (hm : ∀ S, Separate g w S → mgf A β (-mask g w S) ≤ Real.exp (-size S w d ρ/10^18)) :
    Law g w ρ β A := by
  refine ⟨hp,hm,fun S h => ?_⟩
  rw [size,mul_assoc]
  apply le_trans _ (absorb_union hb S.card)
  unfold atypical
  apply union_bound ha β
  intro T hT
  have hi := mem_powerset.mp hT
  have hb' : 0 ≤ B := by linarith only [hb]
  have hk : (S.card:ℝ) = T.card + ((S \ T).card:ℝ) := by
    exact_mod_cast (add_comm _ _).trans (card_sdiff_add_card_eq_card hi) |>.symm
  rcases le_total (S.card:ℝ) (2*T.card) with hl|hl
  · have ht : Separate g w T := fun x hx y hy => h x (hi hx) y (hi hy)
    apply le_trans (tail β ha (s := -(T.card*B/10^19)) _ (hm T ht)) _
    swap
    · rw [Real.exp_le_exp,size]
      linarith only [mul_le_mul_of_nonneg_right hl hb',mul_nonneg
        (Nat.cast_nonneg (α := ℝ) T.card) hb']
    intro i hh
    rw [neg_potential,mask_potential g hw,neg_le_neg_iff]
    exact (sum_le_sum hh.1).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)
  have ht : Separate g w (S \ T) :=
    fun x hx y hy => h x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  apply le_trans (tail β ha (s := (S \ T).card*(10^12*B)) _ (hp _ ht)) _
  swap
  · rw [Real.exp_le_exp,size]
    have hn : (S.card:ℝ) ≤ 2*(S \ T).card := by linarith only [hk,hl]
    linarith only [mul_le_mul_of_nonneg_right hn hb',mul_nonneg
      (Nat.cast_nonneg (α := ℝ) (S \ T).card) hb']
  intro i hh
  rw [mask_potential g hw]
  exact le_trans (by rw [sum_const,nsmul_eq_mul]) (sum_le_sum hh.2)

theorem law (hδ : Simple δ) (hd : Split.Dilute d ν M) (hc : Region t U ν β)
    (hw : Wide I W t U ν) (hn : 4*W ≤ n) (hr : 10^50 ≤ ν*(W:ℝ)^2)
    (hf : Seed.Profiled I (4*s) ν M) (hs : Deep I s t U ν β) :
    Law g W (ν*M) β H₀ := by
  have hv := hc.hν
  apply deduce g (H_symm ..) hn _
    (fun _ h => upper_moment g hδ hd hc hw hn h hr)
    (fun _ h => lower_moment g hδ hd hc hw hn h hr hf hs)
  have hp : (1:ℝ) ≤ W := by exact_mod_cast (NeZero.pos (4*(4*s)))
  have he : 2 ≤ d := by have := hd.dim; omega
  have hh : (W:ℝ)^2 ≤ (4*(W:ℝ))^d :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hp]) 2).trans
      (pow_le_pow_right₀ (by linarith only [hp]) he)
  exact (show (10:ℝ)^21 ≤ 10^50 by norm_num).trans (hr.trans
    (mul_le_mul (le_mul_of_one_le_right hv.le hd.norm) hh (sq_nonneg _)
      (mul_nonneg hv.le (zero_le_one.trans hd.norm))))

end AH.Swarm
