module

public import Pairing.Pay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A tilted correlation bound, uniform in the time discretization -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wire
open GibbsTrace

variable {n m : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {r : Pins n X W} {δ : I → X} {A B : Op X} {t U μ h a z D : ℝ} {p : Node n X → ℝ}

theorem euler_bound (e : Insertions r A B) (hs : Simple δ)
    (hn : side n = m+m) (hm : 0 < m) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 < h*t) (hc : 256 * Fintype.card I * (h*t) ≤ a)
    (hv : ∀ M : Sites X, 1/2 ≤ verticalPrice a M)
    (hd : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z)
    (hp : ∀ M : Sites X, Priced m z (verticalPrice a M)
      (mask M * stepM (H δ t U μ) h * mask M))
    (hsm : Smooth δ p a) (hD : ∀ i, p (r.last,r.source i) - p (r.first,r.sink i) ≤ -D) :
    |(cycleProd (raw r A B δ t U μ h)).trace| ≤ 16*z * (Real.exp (-D))^(Fintype.card W) *
      2^(Fintype.card W) := by
  rw [← sum_weight]
  have he := signed_bound (net r.rays δ) (sel (W := W)) (weight r A B δ t U μ h)
    (initialSet n X I W) (fun _ ho => weight_valid e ho hs) (cost a (h*t)) factor p
    (16*z) (cost_nn hb.le) factor_one (by positivity)
    (fun ω _ => prescribed ω.2 ω.1) (price r.rays δ ha ha' hb.le hc hsm)
    (fun _ _ hu _ ho hw => closed_cost hw e ho hu hs hb hv hd hp hn hm)
  apply he.trans
  rw [initialSet,prod_image jump_inj.injOn,prod_image jump_inj.injOn]
  simp only [tilt,net,cost,dst,src,jumper,Pins.rays,one_mul,factor,prod_const,card_univ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => Real.exp_le_exp.mpr (hD i)

theorem dt_zero : Tendsto dt atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin dt_pos

theorem eventual_small (c : ℝ) : ∀ᶠ N in atTop, dt N * c ≤ 1 := by
  have h : Tendsto (fun N => dt N*c) atTop (𝓝 0) := by simpa using dt_zero.mul_const c
  exact h.eventually (ge_mem_nhds zero_lt_one)

omit [Fintype I] [Fintype W] [AddCommGroup X] in
theorem eventual_vertical (β U : ℝ) :
    ∀ᶠ N in atTop, ∀ M : Sites X, 1/2 ≤ verticalPrice (dt N * β * U / 4) M := by
  rw [Filter.eventually_all]
  intro M
  have he : Tendsto (fun N => verticalPrice (dt N * β * U / 4) M) atTop (𝓝 1) := by
    simpa only [verticalPrice,zero_mul,zero_div,neg_zero,Real.exp_zero] using
      ((((dt_zero.mul_const β).mul_const U).div_const 4).neg.mul_const (M.card:ℝ)).rexp
  exact he.eventually (le_mem_nhds (by norm_num))

omit [Fintype I] [Fintype W] [AddCommGroup X] in
theorem eventual_quiet (X : Type) [Fintype X] (hz : 0 < z) :
    ∀ᶠ N : ℕ in atTop, Fintype.card (Fock X) * (1/2:ℝ)^N ≤ z := by
  have ht : Tendsto (fun N : ℕ => Fintype.card (Fock X) * (1/2:ℝ)^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (Fintype.card (Fock X):ℝ)
  exact ht.eventually (ge_mem_nhds hz)

variable {β : ℝ}

theorem eventual_euler (W : Type) [Fintype W] (hs : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hc : 1024 * Fintype.card I * t ≤ U) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (r : Pins n X W) (A B : Op X) (p : Node n X → ℝ) (D : ℝ),
    N = side n → side n = m+m → Insertions r A B → Smooth δ p (dt N * β * U/4) →
    (∀ i, p (r.last,r.source i) - p (r.first,r.sink i) ≤ -D) →
    |(cycleProd (raw r A B δ t U μ (dt N * β))).trace| ≤
      32*Z δ t U μ β * (Real.exp (-D))^(Fintype.card W) * 2^(Fintype.card W) := by
  have hz : 0 < Z δ t U μ β := total_pos (H_symm δ t U μ).eq _
  filter_upwards [eventually_project hs t hU hμ hβ, eventual_vertical (X := X) β U,
    eventual_quiet X (by positivity : 0 < 2*Z δ t U μ β),eventual_small (β*U/4),
    eventually_gt_atTop (0 : ℕ)] with N hp hv hd ha hn n m r A B p d e f hi hsm hD
  have hm : 0 < m := by omega
  have hf : N = m+m := e.trans f
  rw [hf] at hd
  have hdt : 0 < dt N := by unfold dt; positivity
  rw [show 32 * Z δ t U μ β = 16 * (2 * Z δ t U μ β) by ring]
  apply euler_bound hi hs f hm (by positivity) (by positivity) _ (by positivity) _
    hv hd (fun M => hp M m hf) hsm hD
  · linarith only [ha]
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_pos hdt hβ).le]

end AH.Wire
