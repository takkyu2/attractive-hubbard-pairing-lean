module

public import Pairing.ManyPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of an arbitrary collection of spin-changing insertions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker
namespace AH.Wire.Many
open Records

variable {n m : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {r : Rays n X W} {δ : I → X} {M : Finset (Coord n)} {A : Coord n → Op X}
  {t U μ β u a z R : ℝ} {p : Node n X → ℝ}

def total (M : Finset (Coord n)) (A : Coord n → Op X) (S : Mark X → Op X) :=
  ∑ T : Tape n X, |(cycleProd (fun k => place M A S k (T k))).trace|

theorem bound (e : Setup r M) (hq : ∀ k ∈ M, ∀ z, Shift (spin z) (A k) (delta r (k,z)))
    (hA : ∀ k ∈ M, UnitCross (A k)) (hs : Simple δ) (hn : side n = m+m) (hm : 0 < m)
    (hz : 0 ≤ z) (hR : 0 < R) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 < u*β*t) (hc : 128*Fintype.card I*(u*β*t)*R ≤ a)
    (hv : ∀ P : Sites X, 1/2 ≤ verticalPrice a P)
    (hd : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z)
    (hf : 0 ≤ factor0 X U β u) (hl : factor0 X U β u ≤ 1) (h₀ : 0 ≤ u*(β*U/2))
    (hp : ∀ (P : Sites X) (s : Bool), Priced m z (verticalPrice a P) (protectedStep δ t U μ β P s u))
    (hsm : Smooth δ p a R) :
    total M A (ordinary δ t U μ β u) ≤
      4^M.card*z * (∏ i, Real.exp (p (arrive r i) - p (depart r i))) * 2^(Fintype.card W) := by
  change ∑ T : Tape n X, |(cycleProd (fun k => collect M A δ t U μ β u k (T k))).trace| ≤ _
  simp_rw [← contribution_sum]
  apply (grouped_bound (net r δ) (sel (W := W)) (contribution M A δ t U μ β u)
    (initialSet n X I W) (fun _ _ ho => valid (traffic (recorded ho e hq) hs))
    (cost a (u*β*t)) factor p (4^M.card*z) (cost_nn hb.le) factor_one (by positivity)
    (fun ω => prescribed ω.2 ω.1) (wide_price r δ hR ha ha' hb.le hc hsm)
    (fun _ _ hu _ _ ho hw => closed hw hA (recorded ho e hq) hu hs hv hd hf hl h₀ hb hp hn hm)).trans_eq
  rw [initialSet,prod_image jump_inj.injOn,prod_image jump_inj.injOn]
  simp only [tilt,net,cost,Wire.dst,Wire.src,jumper,one_mul,factor,prod_const,card_univ,arrive,depart]

theorem eventual_bound (W : Type) [Fintype W] (hs : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (μ : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hc : 512*Fintype.card I*t*R ≤ U) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (r : Rays n X W) (M : Finset (Coord n)) (A : Coord n → Op X)
      (p : Node n X → ℝ), N = side n → side n = m+m → Setup r M →
      (∀ k ∈ M, ∀ z, Shift (spin z) (A k) (delta r (k,z))) → (∀ k ∈ M, UnitCross (A k)) →
      Smooth δ p (dt N * β * U/4) R →
      total M A (ordinary δ t U μ β (dt N)) ≤ 4^M.card * (2*Z δ t U μ β) *
        (∏ i, Real.exp (p (arrive r i) - p (depart r i))) * 2^(Fintype.card W) := by
  have hz := Z_pos δ t U μ β
  filter_upwards [prepaid_prices δ t U μ β hU hβ,eventual_vertical (X := X) β U,
    eventual_quiet X (by positivity : 0 < 2*Z δ t U μ β),eventual_small (β*U/4),
    eventual_small (β*U/2*Fintype.card X),eventually_gt_atTop (0:ℕ)]
      with N hp hv hd ha h₀ hn n m r M A p e f hi hq hA hsm
  have hm : 0 < m := by omega
  have he : N = m+m := e.trans f
  rw [he] at hd
  have hdt : 0 < dt N := by unfold dt; positivity
  apply bound hi hq hA hs f hm (by positivity) hR (by positivity) _ (by positivity) _
    hv hd (sub_nonneg.mpr h₀) (sub_le_self _ (by positivity)) (by positivity)
    (fun P s => hp P s m he) hsm
  · linarith only [ha]
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_pos hdt hβ).le]

end AH.Wire.Many
