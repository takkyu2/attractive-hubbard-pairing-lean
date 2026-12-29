module

public import Pairing.RiseLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Good rows and columns by averaging on the diagonal of a periodic square -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

def budget (K : ℕ) (g : Height n) (c : Site n) :=
  ∀ r : ℕ, 0 < r → ∑ e ∈ fromSet (disk c r), (grad n g e).natAbs ≤ K*r^2

def point (c : Site n) (k : ℕ) := spot c (k:ℤ) (k:ℤ)

def bill (g : Height n) (z : Site n) (r : ℕ) :=
  ∑ e ∈ lines z (3*r) z, (grad n g e).natAbs

theorem point_close (c : Site n) {k : ℕ} (hk : k < r) : dist c (point c k) ≤ r :=
  spot_dist c (by simpa using hk.le) (by simpa using hk.le)

theorem diagonal {a b : ℕ} (ha : a < side n) (hb : b < side n)
    (he : coord d (point c a) = coord d (point c b)) : a = b := by
  have hp : (a:QXY.Coord n) = b := by
    cases d <;> simpa [coord,point,spot,project] using he
  have ht := congrArg ZMod.val hp
  rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at ht

theorem line_unique (hl : r ≤ side n) {a b : ℕ} (ha : a ∈ range r) (hb : b ∈ range r)
    (hf : e ∈ lines (point c a) (3*r) (point c a))
    (hg : e ∈ lines (point c b) (3*r) (point c b)) : a = b :=
  diagonal ((mem_range.mp ha).trans_le hl) ((mem_range.mp hb).trans_le hl)
    (((mem_filter.mp hf).2).symm.trans (mem_filter.mp hg).2)

theorem total_lines (hl : r ≤ side n) (g : Height n) (c : Site n) :
    ∑ k ∈ range r, bill g (point c k) r ≤
      ∑ e ∈ fromSet (disk c (4*r)), (grad n g e).natAbs := by
  let B (k : ℕ) := lines (point c k) (3*r) (point c k)
  have hd : (range r : Set ℕ).PairwiseDisjoint B := by
    intro a ha b hb hne
    exact disjoint_left.mpr fun e hf hg => hne (line_unique hl ha hb hf hg)
  change (∑ k ∈ range r, ∑ e ∈ B k, (grad n g e).natAbs) ≤ _
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset
  intro e he
  obtain ⟨k,hk,hh⟩ := mem_biUnion.mp he
  have hn := mem_disk.mp (from_iff.mp (mem_filter.mp hh).1)
  have hm := point_close c (mem_range.mp hk)
  exact from_iff.mpr (mem_disk.mpr ((dist_tri _ (point c k) _).trans
    ((Nat.add_le_add hm hn).trans (by omega))))

theorem good (hb : budget K g c) (hr : 0 < r) (hl : r ≤ side n) :
    ∃ z, dist c z ≤ r ∧ bill g z r ≤ 16*K*r := by
  by_contra! hn
  have ht := sum_lt_sum_of_nonempty (show (range r).Nonempty from ⟨0,mem_range.mpr hr⟩)
    (fun k hk => hn _ (point_close c (mem_range.mp hk)))
  rw [sum_const,card_range,smul_eq_mul] at ht
  exact (ht.trans_le ((total_lines hl g c).trans (hb (4*r) (by omega)))).ne (by ring)

theorem side_bound (x y : Site n) : dist x y ≤ side n := by
  have h := dist_le (project_pick x) (project_pick y)
  apply h.trans
  rw [sep,pick,pick]
  have ha := x.1.val_lt
  have hb := y.1.val_lt
  have hc := x.2.val_lt
  have hd := y.2.val_lt
  simp only
  omega

end AH.Park
