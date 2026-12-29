module

public import Pairing.GatePure
public import Pairing.SwitchPrice
public import Pairing.MinorMoment
import Mathlib.Tactic.Ring

/-! # The absolute first moment of a minor on the original unmodified record measure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open Records Wire Wire.Many Wick

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I) {n k : ℕ}

def board {l : ℕ} (R : Record X l) (j : Fin l) :=
  (letters δ t U μ β i (dt l) (R j)).val

theorem empty_trace {l : ℕ} (R : Record X l) (F : Fin l → Single X) :
    Wick.amplitude (board δ t U μ β i R) F ∅ = value (rows δ t U μ β i R) := by
  simp only [Wick.amplitude,Wick.field,notMem_empty,ite_false,mul_one,weight_eq,word,chain_val,board,ordered]

variable (v w : Fin k → Fin (side n)) (F : Fin (side n) → Single X)

def moment :=
  ∑ R : Record X (side n), |mass U β R| * minorWeight (board δ t U μ β i R) F v w

theorem full_trace (R : Record X (side n)) (S : Finset (Fin (side n))) :
    (cycleProd (fun j => intact (times S) (layer F) (combined δ t U μ β i (dt (side n))) j
      (R ((zIndex n).symm j)))).trace =
    mass U β R * (Wick.amplitude (board δ t U μ β i R) F S * Wick.amplitude (board δ t U μ β i R) F ∅) := by
  let P := board δ t U μ β i R
  let Q (j : Coord n) := P ((zIndex n).symm j)
  let p (j : Coord n) := rates (β*U/2) (β*U/2*Fintype.card X) (dt (side n)) (R ((zIndex n).symm j))
  let B (j : Coord n) := Q j * Wick.field F S ((zIndex n).symm j)
  have he (j : Coord n) : intact (times S) (layer F) (combined δ t U μ β i (dt (side n))) j
      (R ((zIndex n).symm j)) = p j • (B j ⊗ₖ Q j) := by
    change p j • (Q j ⊗ₖ Q j) * (if j ∈ times S then layer F j else 1) = _
    by_cases e : j ∈ times S
    · rw [ite_eq_left e,layer,Matrix.smul_mul,← mul_kronecker_mul,mul_one]
      simp only [B,Wick.field,ite_eq_left (mem_times.mp e)]
    rw [ite_eq_right e,mul_one]
    simp only [B,Wick.field,ite_eq_right (mt mem_times.mpr e),mul_one]
  simp_rw [he]
  rw [kron_trace,← Equiv.prod_comp (zIndex n) p]
  simp only [p,mass,Records.weight,cycleProd,Wick.amplitude,ordered,Function.comp_def,B,Q,P,
    Equiv.symm_apply_apply,Wick.field,notMem_empty,ite_false,mul_one]

theorem moment_eq (hv : StrictMono v) (hw : StrictMono w) (hd : ∀ j l, v j ≠ w l)
    (hf : ∀ j, Creates F (v j)) (hg : ∀ j, Destroys F (w j)) :
    moment δ t U μ β i v w F =
      full (times (slots v ∪ slots w)) (layer F) (combined δ t U μ β i (dt (side n))) := by
  unfold moment full
  rw [← Equiv.sum_comp ((zIndex n).arrowCongr (Equiv.refl (Mark X)))]
  refine sum_congr rfl fun R _ => ?_
  rw [minorWeight_eq (board δ t U μ β i R) F (fun j => letters_pure δ t U μ β i _ (R j)) hv hw hd hf hg,← abs_mul,← full_trace]
  rfl

variable {δ t U β} {ε R : ℝ}

theorem minor_moment (k : ℕ) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ)
    (hβ : 0 < β) (hR : 0 < R) (hc : 512*Fintype.card I*t*R ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (v w : Fin k → Fin (side n)) (x y : Fin k → X)
      (F : Fin (side n) → Single X) (p : Node n X → ℝ),
      N = side n → side n = m+m → StrictMono v → StrictMono w → (∀ i j, v i ≠ w j) →
      (∀ i, F (v i) = (f (x i))ᵀ) → (∀ i, F (w i) = f (y i)) →
      Smooth δ p (dt N * β * U/4) R →
      moment δ t U μ β i v w F ≤ 2*Z δ t U μ β * 32^k *
        (∏ i, Real.exp (p (zIndex n (w i), y i) - p (zIndex n (v i), x i))) + ε := by
  filter_upwards [uniform i (radius_one (X := X)) (Fin k) (k+k) hs ht hU μ hβ hR hc hε]
    with N h n m v w x y F p hn hm hv hw hd hf hg hp
  have he : (times (slots v ∪ slots w)).card = k+k := by
    rw [times_card,card_union_of_disjoint (separated hd),slots,slots,
      card_image_of_injective _ hv.injective,card_image_of_injective _ hw.injective,
      card_univ,Fintype.card_fin]
  have hu := probes hv hw hd hf hg
  have ha := h n m (rays v w x y) (times (slots v ∪ slots w)) (layer F) p hn hm
    (setup hv hw hd x y) he.le (fun i hi => (hu i hi).1) (fun i hi => (hu i hi).2.2)
    (fun i hi => (hu i hi).2.1) hp
  rw [moment_eq _ _ _ _ _ _ _ _ _ hv hw hd (fun i => ⟨_,hf i⟩) (fun i => ⟨_,hg i⟩)]
  rw [hn] at ha
  refine ha.trans_eq ?_
  rw [he,pow_add,Fintype.card_fin,show (32:ℝ) = 4*4*2 by norm_num,mul_pow,mul_pow]
  simp only [arrive,depart,rays,Function.comp_apply]
  ring

end AH.Sweep
