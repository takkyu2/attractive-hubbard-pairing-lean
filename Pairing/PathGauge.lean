module

public import Pairing.PathOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Labeling the copies of a sheet by the observable used in the translation estimate -/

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

structure Gauge (p : Field n) where
  W : Stream n → ℝ
  rotate : ∀ f, Period W (rot n f)
  one : ∀ w, W (w+realFlow p) = W w + 1

def Gauge.zone (L : Gauge p) (M : Medium n) (b : ℝ) : Zone n where
  P := realFlow p
  whole e := ⟨p e,rfl⟩
  M := M
  W := L.W
  rotates := L.rotate
  adds := L.one
  budget := b

theorem Gauge.copies (L : Gauge p) (w : Stream n) (k : ℤ) :
    L.W (w+(k:ℝ) • realFlow p) = L.W w + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [Int.cast_add,Int.cast_one,add_smul,one_smul,← add_assoc,L.one,ih,add_assoc]
  | pred j ih =>
    have hv := L.one (w+(((-(j:ℤ)-1:ℤ):ℝ) • realFlow p))
    rw [add_assoc,Int.cast_sub,Int.cast_one,sub_smul,one_smul,sub_add_cancel,ih] at hv
    rw [Int.cast_sub,Int.cast_one,sub_smul,one_smul]
    linarith

theorem Gauge.shift (L : Gauge p) (hs : Shift R p k (u-v)) :
    L.W (realFlow u) = L.W (realFlow v) + k := by
  obtain ⟨g,hg⟩ := hs.1
  rw [show u = v+(k • p + grad n g) from by rw [← hg]; abel,
    real_add,real_shift,via,← add_assoc,L.rotate _ _,L.copies]

theorem Leaf.index (L : Gauge p) (ha : ∀ z, A₀ z → L.W (realFlow z) = 0)
    (hu : Leaf m h F R p A₀ k u) : L.W (realFlow u) = k := by
  obtain ⟨v,hv,_,_,hs⟩ := hu
  rw [L.shift hs,ha v hv,zero_add]

theorem sheet_slice (L : Gauge p) (ha : ∀ z, A₀ z → L.W (realFlow z) = 0)
    (k : ℤ) (u : Field n) :
    slice L.W k (indicator (sheet m h F R p A₀)) (realFlow u) =
      bit (Leaf m h F R p A₀ k u) := by
  rw [slice,indicator_at]
  by_cases hu : Leaf m h F R p A₀ k u
  · rw [ite_eq_left (hu.index L ha),bit_true hu,bit_true (show sheet m h F R p A₀ u from ⟨_,hu⟩)]
  rw [bit_false hu]
  split
  next he =>
    apply bit_false
    rintro ⟨j,hj⟩
    have hi : j = k := Int.cast_injective (α := ℝ) ((hj.index L ha).symm.trans he)
    exact hu (hi ▸ hj)
  rfl

end AH.Park
