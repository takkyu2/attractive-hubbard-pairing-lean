module

public import Pairing.PathShift
import Mathlib.Tactic.Abel

/-! # Disjointness of translated observations, including different read sets -/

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

def Leaf (m h : ℕ) (F R : Finset (Bond n)) (p : Field n) (A₀ : Field n → Prop)
    (k : ℤ) (u : Field n) :=
  ∃ z, A₀ z ∧ works m h F z ∧ readSet m h F z = R ∧ Shift R p k (u-z)

theorem Leaf.base (ha : A₀ u) (hw : works m h F u) (p : Field n) :
    Leaf m h F (readSet m h F u) p A₀ 0 u :=
  ⟨u,ha,hw,rfl,by rw [sub_self]; exact Shift.zero ..⟩

theorem Leaf.add (ha : Leaf m h F R p A₀ k u) (hv : Shift R p l v) :
    Leaf m h F R p A₀ (k+l) (u+v) := by
  obtain ⟨z,hz,hw,hr,hs⟩ := ha
  exact ⟨z,hz,hw,hr,by rw [add_sub_right_comm]; exact hs.add hv⟩

theorem Leaf.zero (ha : Leaf m h F R p A₀ k u) (he : e ∈ F) : u e = 0 := by
  obtain ⟨z,_,hw,rfl,hs⟩ := ha
  have hh := hs.2 e (read_frozen _ _ _ _ he)
  simpa only [Pi.sub_apply,hw.1 e he,sub_zero] using hh

theorem same_read (hu : Shift (readSet m h F u) p k (q-u))
    (hv : Shift (readSet m h F v) p k (q-v)) : readSet m h F u = readSet m h F v := by
  suffices ∀ r ≤ Fintype.card (Bond n), scan m h F u r = scan m h F v r from this _ le_rfl
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    have ht := ih (Nat.le_of_succ_le hr)
    have hh : shares (scan m h F u r) u v := hu.compare hv
      (scan_mono m h F u (Nat.le_of_succ_le hr))
      (by rw [ht]; exact scan_mono m h F v (Nat.le_of_succ_le hr))
    rw [scan,scan,hh.more_eq,ht]

theorem Leaf.unique (hu : Leaf m h F R p A₀ k u) (hv : Leaf m h F S p A₀ k u) :
    R = S := by
  obtain ⟨z,_,_,rfl,hz⟩ := hu
  obtain ⟨w,_,_,rfl,hw⟩ := hv
  exact same_read hz hw

end AH.Park
