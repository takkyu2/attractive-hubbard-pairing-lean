module

public import Pairing.CoverMass
public import Pairing.MildGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The gradient cost of the density gauge on a sparse family -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n)
  {t U ν M β α : ℝ} {u : Arc X I → ℝ} {a : X → ℝ} {S : Finset X}
  (hδ : Simple δ) (hd : Split.Dilute (Fintype.card I) ν M) (hc : Region t U ν β)
  (hu : Split.Mild ν u a) (hw : Wide I w t U ν) (hn : 4*w ≤ n)
  (h : Separate g w S) (hr : 10^50 ≤ ν*(w:ℝ)^2) (hα : |α| ≤ 64)
local notation "d" => Fintype.card I
local notation "T" => deformed δ t U u a
local notation "F" => blanket g w S
local notation "D" => load δ T β ν
local notation "V" => size S w d (ν*M)
local notation "J" => scale t U
include hδ hd hc hu hn h hr hα

theorem expense_one (e : Arc X I) :
    t * ev T β ((ratio δ (α • F) e-1) • bond δ e) ≤
    (200000/(w:ℝ)^2*(5000*J)) * (mask g w S (dst δ e)*D (dst δ e)) := by
  have he := ratio_bounds g hn h hc.one hr hα e
  have hx : ∃ j, src δ e = near δ (dst δ e) j := by
    rcases e with ⟨⟨x,i⟩,b⟩
    cases b
    · exact ⟨(i,true),by simp [dst,src,near,offset]⟩
    exact ⟨(i,false),rfl⟩
  obtain ⟨j,hj⟩ := hx
  rw [ev_smul,bond,ev_add,mul_left_comm,hj]
  have hb := link_activity δ hc hd.dim hu.toAdmissible hδ (dst δ e) j
  have hm := (mask_val g h (dst δ e)).1
  unfold Block.transferEV at hb
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr he.1)).trans
  apply (mul_le_mul he.2.1 hb (abs_nonneg _) (by positivity)).trans_eq
  ring

include hw
theorem expense :
    t * ev T β (tiltCost δ (α • F)) ≤ J*(ν/1024)*(V/10^19) := by
  have hv := hc.hν
  have hj := (hc.window.cold hd.dim).Jpos
  have hm := zero_lt_one.trans_le hd.norm
  have hw' : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  have hs : 0 ≤ V := by unfold size; positivity
  have h₁ : 200000/(w:ℝ)^2 ≤ ν/10^44 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hr]
  let f := fun x => mask g w S x * D x
  have h₂ : ∑ e, f (dst δ e) ≤ 6*(10^9*V) := by
    rw [← sum_near δ (fun x _ => f x)]
    simp only [sum_const,card_univ,dir_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      ← Finset.mul_sum]
    have hh : (d:ℝ) ≤ 3 := by have := hd.dim; exact_mod_cast (show d ≤ 3 by omega)
    apply (mul_le_mul_of_nonneg_left (cover_load g hδ hd hc hu hw hn S)
      (show 0 ≤ 2*(d:ℝ) by positivity)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)
  rw [tiltCost,walk,ev_sum,Finset.mul_sum]
  apply (sum_le_sum fun e _ => expense_one g hδ hd hc hu hn h hr hα e).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity :
    0 ≤ 200000/(w:ℝ)^2*(5000*J))).trans
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ J*V by positivity),
    show 0 ≤ J*ν*V by positivity]

end AH.Swarm
