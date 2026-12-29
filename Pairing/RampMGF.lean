module

public import Pairing.GaugeCost
public import Pairing.CoverExpense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform exponential moment comparison at a short thermal time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Spectral Effective Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {n w : ℕ} [NeZero n] [NeZero w] (g : Grid δ n)
  {t U ν M β α θ r : ℝ} {S : Finset X}
local notation "d" => Fintype.card I
local notation "H₀" => H δ t U (chem d t U ν)
local notation "J" => scale t U
local notation "F" => blanket g w S
local notation "V" => size S w d (ν*M)

private theorem calibrate {B : ℝ} (hb : 0 < B) (hv : 0 < ν) (hl : 1000000000 ≤ ν*B) :
    ∃ k : ℕ, 0 < k ∧ ∃ p : ℝ, ν/1024 ≤ p ∧ p ≤ ν/512 ∧ B*p = (k:ℝ)+k := by
  let k := ⌈ν*B/2048⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have h₁ : ν*B/2048 ≤ (k:ℝ) := Nat.le_ceil _
  have h₂ : (k:ℝ) < ν*B/2048 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨k,hk,((k:ℝ)+k)/B,?_,?_,mul_div_cancel₀ _ hb.ne'⟩
  · rw [le_div_iff₀ hb]; linarith only [h₁]
  rw [div_le_iff₀ hb]; linarith only [h₂,hl]

theorem tested (hδ : Simple δ) (hd : Split.Dilute d ν M) (hc : Region t U ν β)
    (hw : Wide I w t U ν) (hn : 4*w ≤ n)
    (h : Separate g w S) (hr : 10^50 ≤ ν*(w:ℝ)^2) (hα : |α| ≤ 64)
    (he : ∀ (u : Arc X I → ℝ) (a : X → ℝ), Split.Mild ν u a →
      V/10^19 + α*(∑ x, F x * amount (deformed δ t U u a) β x) ≤ r) :
    mgf H₀ β (α • F) ≤ Real.exp r := by
  have hv := hc.hν
  have hm := zero_lt_one.trans_le hd.norm
  have hb := (hc.window.cold hd.dim).hβ
  have hj := (hc.window.cold hd.dim).Jpos
  obtain ⟨k,hk,p,hl,hp,heq⟩ := calibrate (mul_pos hb hj) hv hc.low
  apply mgf_bound δ hb hk heq
  intro z hz
  obtain ⟨γ,hγ,rfl⟩ : ∃ γ : ℝ, |γ| ≤ 64 ∧ z = γ • F := by
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨0,by norm_num,by rw [zero_smul]⟩
    exact ⟨α,hα,mem_singleton.mp hz⟩
  have hu := mild g hn h hc.one hr hd.dim hv hl hp hα hγ
  let T := changed δ t U ν p (α • F) (γ • F)
  have hf : ev T β (Effective.field (α • F)) = α*(∑ x, F x * amount T β x) := by
    simp only [Effective.field,ev_sum,ev_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      mul_assoc,amount]
  have hg : t*ev T β (tiltCost δ (γ • F)) ≤ J*p*(V/10^19) := by
    apply (expense g hδ hd hc hu hw hn h hr hγ).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hj.le)
      (by unfold size; positivity)
  have hs : β*J*p = (k:ℝ)+k := heq
  have hp' : 0 < p := by linarith only [hl,hv]
  change β*ev T β (H₀ - changed δ t U ν p (α • F) (γ • F)) ≤ _
  rw [difference,ev_add,ev_smul,ev_smul,hf,← hs, mul_assoc β J, mul_assoc β (J*p)]
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply (add_le_add_left hg _).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he _ _ hu) (mul_pos hj hp').le

end AH.Swarm
