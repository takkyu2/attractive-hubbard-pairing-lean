module

public import Pairing.MaskShift
public import Pairing.Measurement
public import Pairing.RampMGF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous one-time occupation moments in the undeformed Gibbs state -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w s : ℕ} [NeZero n] [NeZero w] [NeZero s] (g : Grid δ n)
  {t U ν M β : ℝ} {S : Finset X}
  (hδ : Simple δ) (hd : Split.Dilute (Fintype.card I) ν M) (hc : Region t U ν β)
local notation "d" => Fintype.card I
local notation "H₀" => H δ t U (chem d t U ν)
local notation "V" => size S w d (ν*M)

variable (hw : Wide I w t U ν) (hn : 4*w ≤ n)
  (h : Separate g w S) (hr : 10^50 ≤ ν*(w:ℝ)^2)
include hδ hd hc hw hn h hr

theorem upper_moment : mgf H₀ β (mask g w S) ≤ Real.exp (10^11*V) := by
  have hi : d ≤ 3 := by have := hd.dim; omega
  apply average β (H_symm ..) (dominate_mask g hn hi S)
  intro z
  apply tested g hδ hd hc hw hn (shift_separate g h _) hr (by norm_num)
  intro u a hu
  have he := cover_ceiling g hδ hd hc hu hw hn (shift S (slide g w z))
  have hh : size (shift S (slide g w z)) w d (ν*M) = V := by rw [size,shift_card,size]
  rw [hh] at he ⊢
  have hv := hc.hν
  have hm := zero_lt_one.trans_le hd.norm
  linarith only [he,show 0 ≤ V by unfold size; positivity]

omit hw hn h hr in
theorem lower_moment (hw' : Wide I (4*(4*s)) t U ν) (hn' : 4*(4*(4*s)) ≤ n)
    (h' : Separate g (4*(4*s)) S) (hr' : 10^50 ≤ ν*((4*(4*s):ℕ):ℝ)^2)
    (hf : Seed.Profiled I (4*s) ν M) (hs : Deep I s t U ν β) :
    mgf H₀ β (-mask g (4*(4*s)) S) ≤ Real.exp (-(size S (4*(4*s)) d (ν*M))/10^18) := by
  have he (x : X) : (-mask g (4*(4*s)) S) x ≤ ((-1:ℝ) • blanket g (4*(4*s)) S) x := by
    rw [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,neg_le_neg_iff]
    exact (blanket_val g hn' _ x).2
  apply (monotone β (H_symm ..) he).trans
  apply tested g hδ hd hc hw' hn' h' hr' (by norm_num)
  intro u a hu
  have hv := hc.hν
  have hm := zero_lt_one.trans_le hd.norm
  have h₀ : 0 ≤ size S (4*(4*s)) d (ν*M) := by unfold size; positivity
  linarith only [cover_floor g hδ hd hc hu hf hs hn' S,h₀]

end AH.Swarm
