module

public import Pairing.SwarmScale
public import Pairing.CountLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coupling threshold is independent of temperature and period -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Swarm
open Spectral Cell Split

variable {K ν M : ℝ} {s : ℕ} [NeZero s] {I : Type} [Fintype I]
local notation "W" => (4*(4*s):ℕ)
local notation "d" => Fintype.card I

private theorem price_limit (I : Type) [Fintype I] (w : ℕ) [NeZero w] (hv : 0 < ν) :
    ∀ᶠ b : ℝ in 𝓝 0, price I w ν*b ≤ ν^2*(4*(w:ℝ))^Fintype.card I/10^20 := by
  have hw : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  have ht := (tendsto_id : Tendsto (fun b : ℝ => b) (𝓝 0) (𝓝 0)).const_mul (price I w ν)
  exact (ht.eventually_lt_const (by rw [mul_zero]; positivity :
    price I w ν*0 < ν^2*(4*(w:ℝ))^Fintype.card I/10^20)).mono fun _ he => he.le

theorem threshold (I : Type) [Fintype I] (hv : 0 < ν) (hs : 10^50 ≤ ν*(s:ℝ)^2)
    (hv' : ν ≤ 1/1000000) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β, 0 < t → 0 < U → t/U < ε → 10^24 ≤ ν*(β*scale t U) →
      Region t U ν β ∧ Deep I s t U ν β ∧ Wide I W t U ν ∧ 10^50 ≤ ν*(W:ℝ)^2 := by
  have h₀ : ∀ᶠ b : ℝ in 𝓝 0, b < ν^2/1000000000000000 :=
    gt_mem_nhds (by positivity)
  have h₁ : ∀ᶠ b : ℝ in 𝓝 0, (4*(s:ℝ))^Fintype.card I*(1000*b)^2 < 1/2 := by
    have ht := (((tendsto_id : Tendsto (fun b : ℝ => b) (𝓝 0) (𝓝 0)).const_mul 1000).pow 2).const_mul
      ((4*(s:ℝ))^Fintype.card I)
    exact ht.eventually_lt_const (by norm_num)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ((h₀.and h₁).and
    ((price_limit I (4*s) hv).and (price_limit I W hv)))
  refine ⟨r,hr,?_⟩
  intro t U β ht hu hl hb
  obtain ⟨⟨hp,hq⟩,hk,hw⟩ := h (y := t/U)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos ht hu)]; exact hl)
  have he : 10^50 ≤ ν*(W:ℝ)^2 := by push_cast; linarith only [hs]
  refine ⟨⟨ht,hu,hv,hv',hp.le,by linarith only [hb]⟩,
    ⟨by linarith only [hs],hb,hq.le,?_⟩,⟨by linarith only [he],?_⟩,he⟩
  · rwa [Nat.cast_mul,Nat.cast_ofNat] at hk
  exact hw.trans (div_le_self (by positivity) (by norm_num))

variable [Nonempty I]

theorem uniform (hv : 0 < ν) (hs : 10^50 ≤ ν*(s:ℝ)^2)
    (hv' : ν ≤ 1/1000000) (hd : Dilute (Fintype.card I) ν M)
    (hf : Seed.Profiled I (4*s) ν M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β, 0 < t → 0 < U → t/U < ε → 10^24 ≤ ν*(β*scale t U) →
      ∀ {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X} {n : ℕ} [NeZero n]
        (g : Grid δ n), Simple δ → 4*(4*(4*s)) ≤ n →
          Law g (4*(4*s)) (ν*M) β (H δ t U (chem (Fintype.card I) t U ν)) := by
  obtain ⟨ε,hε,he⟩ := threshold I hv hs hv'
  refine ⟨ε,hε,?_⟩
  intro t U β ht hu hl hb X _ _ δ n _ g hδ hn
  obtain ⟨hc,h₀,hw,hr⟩ := he t U β ht hu hl hb
  exact law g hδ hd hc hw hn hr hf h₀

end AH.Swarm
