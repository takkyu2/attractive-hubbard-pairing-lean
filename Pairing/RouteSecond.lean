module

public import Pairing.RouteBack
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The full two-route second moment comparison for finite binomial labels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ}

open Tie (Window centers coeff)
variable {A W : Finset E} {k : ℕ} {δ : ℝ} {M L : Map n u v a b}

variable {z w : E → ℤ}
variable {j j' : Duo E} {w' : E → ℤ}

local notation "σ" => returnTo L A N k
local notation "𝓦" => high A N (k+1)

def codes (M L : Map n u v a b) (W : Finset E) :=
  (keys M L W).powerset ×ˢ (keys M L W).powerset

omit [Fintype E] in
theorem codes_card (M L : Map n u v a b) (W : Finset E) :
    ((codes M L W).card:ℝ) = (4:ℝ)^(keys M L W).card := by
  rw [codes,card_product,card_powerset]
  push_cast
  rw [← mul_pow]
  norm_num

def collision (M L : Map n u v a b) (δ : ℝ) (W : Finset E) :=
  (4:ℝ)^(keys M L W).card * Real.exp (3*δ)^(both M L W).card

omit [Fintype E] in
theorem label_mem (M L : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (j : Duo E) :
    flags M L A N k j ∈ codes M L (high A N (k+1) (returnTo L A N k j)) :=
  mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,mem_powerset.mpr inter_subset_left⟩

theorem Twin.cost (h : Twin M L A N k D w j) (hh : Window 2 k δ) :
    amount N j.1 * amount N j.2 / amount N w ≤
      Real.exp (3*δ)^(both M L (𝓦 (σ j))).card * amount N (σ j) := by
  have hp := amount_sector (h.send₁.forward h.left)
  rw [h.dest₁] at hp
  rw [div_le_iff₀ hp]
  have he := h.cross.price hh
  rw [Twin.first,h.second,h.dest₁] at he
  refine he.trans ?_
  rw [mul_assoc,mul_comm (amount N w)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) hh.margin.le))
    (card_le_card h.cross.overlap)) (mul_nonneg (amount_nn ..) hp.le)

theorem second (hm : covers M A) (hl : covers L A) (hw : Window 2 k δ)
    (N : E → ℕ) (D : V → ℝ) :
    ∑ w ∈ sector u v N (D+delta a b),
      received M A N k D w * received L A N k D w / amount N w ≤
    ∑ z ∈ sector u v N (D-delta a b), collision M L δ (high A N (k+1) z) * amount N z := by
  simp only [received_mul]
  have he := pack_rows (sector u v N (D+delta a b)) (booked M L A N k D)
    (sector u v N (D-delta a b)) (fun z => codes M L (high A N (k+1) z))
    (fun w j => amount N j.1 * amount N j.2 / amount N w)
    (fun z => Real.exp (3*δ)^(both M L (high A N (k+1) z)).card * amount N z)
    (fun _ => returnTo L A N k) (fun _ => flags M L A N k)
    (fun z _ => mul_nonneg (by positivity) (amount_nn ..))
    (fun _ _ j hj => ⟨(twin hm hl hj).backward,label_mem M L A N k j,(twin hm hl hj).cost hw⟩)
    (fun _ _ _ hj _ _ _ hj' => (twin hm hl hj).unique (twin hm hl hj'))
  simpa only [codes_card,collision,mul_assoc] using he

end AH.Route
