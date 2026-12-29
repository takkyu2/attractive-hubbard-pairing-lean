module

public import Pairing.ParkIsland
import Mathlib.Tactic.Linarith

/-! # Counting connected sets by inserting two-step detours into short walks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

def trail (x : Site n) : ℕ → Finset (Finset (Site n))
  | 0 => {{x}}
  | k+1 => (disk x 1).biUnion fun y => (trail y k).image (insert x)

theorem trail_size (x : Site n) (r : ℕ) : (trail x r).card ≤ 9^r := by
  induction r generalizing x with
  | zero => simp [trail]
  | succ r ih =>
    rw [trail,pow_succ']
    refine card_biUnion_le.trans ((sum_le_sum (fun y _ => card_image_le.trans (ih y))).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (disk_card x 1)

theorem forward (h : P ∈ trail y r) (he : dist x y ≤ 1) :
    insert x P ∈ trail x (r+1) := by
  rw [trail]
  exact mem_biUnion.mpr ⟨y,mem_disk.mpr he,mem_image_of_mem _ h⟩

theorem trail_start (h : P ∈ trail x r) : x ∈ P := by
  cases r with
  | zero =>
    rw [trail,mem_singleton] at h
    simp [h]
  | succ r =>
    rw [trail] at h
    obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact mem_insert_self ..

theorem detour (h : P ∈ trail z r) (hx : x ∈ P) (he : dist x y ≤ 1) :
    insert y P ∈ trail z (r+2) := by
  induction r generalizing z P with
  | zero =>
    rw [trail,mem_singleton] at h
    subst P
    rw [mem_singleton] at hx
    subst z
    have hh : ({x} : Finset (Site n)) ∈ trail x 0 := by simp [trail]
    simpa using forward (forward hh ((dist_symm _ _).trans_le he)) he
  | succ k ih =>
    by_cases hz : x = z
    · subst z
      have ht := forward (forward h ((dist_symm _ _).trans_le he)) he
      rwa [insert_comm,insert_eq_of_mem hx] at ht
    rw [trail] at h
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp h
    rw [insert_comm]
    exact forward (ih hq ((mem_insert.mp hx).resolve_left hz)) (mem_disk.mp ha)

end AH.Park
