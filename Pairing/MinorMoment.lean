module

public import Pairing.MinorSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform weighted first moment of all orders of Gaussian minors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wick
open Wire Wire.Many

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U β R ε : ℝ}

theorem minor_moment (k : ℕ) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ)
    (hβ : 0 < β) (hR : 0 < R) (hc : 512*Fintype.card I*t*R ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (v w : Fin k → Fin (side n)) (x y : Fin k → X)
      (F : Fin (side n) → Single X) (p : Node n X → ℝ),
      N = side n → side n = m+m → StrictMono v → StrictMono w → (∀ i j, v i ≠ w j) →
      (∀ i, F (v i) = (f (x i))ᵀ) → (∀ i, F (w i) = f (y i)) →
      Smooth δ p (dt N * β * U/4) R →
      moment δ t U μ β (dt N) v w F ≤ 2*Z δ t U μ β * 32^k *
        (∏ i, Real.exp (p (zIndex n (w i), y i) - p (zIndex n (v i), x i))) + ε := by
  filter_upwards [Many.uniform (radius_one (X := X)) (Fin k) (k+k) hs ht hU μ hβ hR hc hε]
    with N h n m v w x y F p hn hm hv hw hd hf hg hp
  have he : (times (slots v ∪ slots w)).card = k+k := by
    rw [times_card,card_union_of_disjoint (separated hd),slots,slots,
      card_image_of_injective _ hv.injective,card_image_of_injective _ hw.injective,
      card_univ,Fintype.card_fin]
  have hu := probes hv hw hd hf hg
  have ha := h n m (rays v w x y) (times (slots v ∪ slots w)) (layer F) p hn hm
    (setup hv hw hd x y) he.le (fun i hi => (hu i hi).1) (fun i hi => (hu i hi).2.2)
    (fun i hi => (hu i hi).2.1) hp
  rw [moment_eq _ _ _ _ _ _ _ _ hv hw hd (fun i => ⟨_,hf i⟩) (fun i => ⟨_,hg i⟩)]
  refine ha.trans_eq ?_
  rw [he,pow_add,Fintype.card_fin,show (32:ℝ) = 4*4*2 by norm_num,mul_pow,mul_pow]
  simp only [arrive,depart,rays,Function.comp_apply]
  ring

end AH.Wick
