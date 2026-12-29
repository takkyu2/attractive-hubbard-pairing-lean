module

public import Pairing.SheetDensity
import Mathlib.Tactic.Linarith

/-! # The two adjacent masses pay for the observed source mass -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

def home (m h : ℕ) (F R : Finset (Bond n)) (A₀ : Field n → Prop) (u : Field n) :=
  A₀ u ∧ works m h F u ∧ readSet m h F u = R

def away (m h : ℕ) (F R : Finset (Bond n)) (p : Field n) (A₀ : Field n → Prop)
    (k : ℤ) (u : Field n) := Leaf m h F R p A₀ k u ∧ works m h F u

theorem amount_mono (hw : Weight (onField M)) {E H : Field n → Prop}
    (hs : ∀ u, E u → H u) : amount M E ≤ amount M H := by
  refine (hw.mask E).sum.tsum_le_tsum ?_ (hw.mask H).sum
  intro u
  refine mul_le_mul_of_nonneg_left ?_ (hw.nn u)
  by_cases he : E u
  · rw [bit_true he,bit_true (hs _ he)]
  rw [bit_false he]
  exact bit_nn _

theorem amount_nn (M : Medium n) (E : Field n → Prop) : 0 ≤ amount M E :=
  tsum_nonneg fun _ => mul_nonneg (M.pos _).le (bit_nn _)

theorem pay_leaf (T : Trial (realFlow p) bgt) (L : Gauge p) (hw : Weight (onField M))
    (ha : ∀ z, A₀ z → L.W (realFlow z) = 0) (m h : ℕ) (F R : Finset (Bond n)) :
    prize T (mask R) * reward bgt * amount M (home m h F R A₀) ≤
      amount M (Leaf m h F R p A₀ 1) + amount M (Leaf m h F R p A₀ (-1)) := by
  have ht := pay (Z := L.zone M bgt) T (indicator_density hw _)
    (sheet_free m h F R p A₀)
  change prize T (mask R) * reward bgt *
      QXY.Ray.count M.w L.W (indicator (sheet m h F R p A₀)) 0 ≤
      score M.w L.W (indicator (sheet m h F R p A₀)) at ht
  rw [score,← Int.cast_zero (R := ℝ),← Int.cast_one (R := ℝ),
    ← Int.cast_neg, sheet_count L ha,sheet_count L ha,sheet_count L ha] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (amount_mono hw ?_)
    (mul_nonneg (prize_nn ..) (reward_pos _).le)) ht
  rintro u ⟨hu,hh,rfl⟩
  exact Leaf.base hu hh _

theorem pay_capped (T : Trial (realFlow p) bgt) (L : Gauge p) (hw : Weight (onField M))
    (ha : ∀ z, A₀ z → L.W (realFlow z) = 0) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (hp : ∀ e, (p e).natAbs ≤ 2) (F R : Finset (Bond n)) :
    prize T (mask R) * reward bgt * amount M (home m h F R A₀) ≤
      amount M (away m h F R p A₀ 1) + amount M (away m h F R p A₀ (-1)) := by
  by_cases he : 0 ∈ mask R ∨ T.point ∈ mask R
  · rw [prize,ite_eq_left he,zero_mul,zero_mul]
    exact add_nonneg (amount_nn ..) (amount_nn ..)
  rw [not_or] at he
  exact (pay_leaf T L hw ha m h F R).trans (add_le_add
    (amount_mono hw fun _ hu => ⟨hu,hu.capacity hh hm T hp he.1 he.2 (.inl rfl)⟩)
    (amount_mono hw fun _ hu => ⟨hu,hu.capacity hh hm T hp he.1 he.2 (.inr rfl)⟩))

end AH.Park
