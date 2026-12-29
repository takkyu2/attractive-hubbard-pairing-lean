module

public import Pairing.RiseAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Lipschitz estimate between two points with quadratic mass growth -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

theorem near_variation (hb : budget K g c) (hr : 0 < r) (hx : dist c x ≤ r) :
    (g c - g x).natAbs ≤ K*r^2 := by
  have h : through (fromSet (disk c r)) c x := by
    intro P hp
    refine propagate (fun z => P c ↔ P z) Iff.rfl (fun e he => ?_) hx
    exact iff_congr Iff.rfl (hp e (from_iff.mpr (mem_disk.mpr he.1)))
  exact (h.osc g).trans (hb r hr)

theorem compare_lines (g : Height n) (h₁ : dist x y ≤ 3*r) (h₂ : dist x y ≤ 3*s) :
    (g x - g y).natAbs ≤ bill g x r + bill g y s := by
  have hx := (line_through (by simp : dist x x ≤ 3*r) h₁ false).osc g
  have hy := (line_through (by simp : dist y y ≤ 3*s)
    ((dist_symm y x).trans_le h₂) true).osc g
  rw [show projectLine true y x = projectLine false x y by rfl] at hy
  unfold bill
  omega

theorem multiscale (hb : budget K g c) (hr : 0 < r) (hl : r ≤ side n)
    (hz : dist c z ≤ r) (ht : bill g z r ≤ 16*K*r) :
    (g c-g z).natAbs ≤ 96*K*r := by
  induction r using Nat.strong_induction_on generalizing z with
  | ind r ih =>
    by_cases he : r = 1
    · subst r
      have hh := near_variation hb hr hz
      simp only [one_pow,mul_one] at hh ⊢
      omega
    let s := (r+1)/2
    have hs : 0 < s ∧ s < r ∧ 3*s ≤ 2*r ∧ r+s ≤ 3*s := by unfold s; omega
    obtain ⟨w,hw,hp⟩ := good hb hs.1 (hs.2.1.le.trans hl)
    have hd : dist z w ≤ r+s :=
      (dist_tri z c w).trans (Nat.add_le_add ((dist_symm z c).trans_le hz) hw)
    have hg := (compare_lines g (r := r) (s := s) (by omega : dist z w ≤ 3*r)
      (hd.trans hs.2.2.2)).trans (Nat.add_le_add ht hp)
    have hh := ih s hs.2.1 hs.1 (hs.2.1.le.trans hl) hw hp
    have h₀ : (g c - g z).natAbs ≤ 96*K*s + (16*K*r+16*K*s) := by omega
    exact h₀.trans (by nlinarith [Nat.mul_le_mul_left K hs.2.2.1])

theorem lipschitz (hx : budget K g x) (hy : budget K g y) :
    (g x - g y).natAbs ≤ 224*K*dist x y := by
  by_cases he : dist x y = 0
  · simp [zero_dist he]
  let r := dist x y
  have hr := Nat.pos_of_ne_zero he
  have hl := side_bound x y
  obtain ⟨a,ha,h₁⟩ := good hx hr hl
  obtain ⟨b,hb,h₂⟩ := good hy hr hl
  have hd : dist a b ≤ 3*r := by
    have ht := dist_tri a x b
    rw [dist_symm a x] at ht
    have hu := dist_tri x y b
    unfold r
    omega
  have h₃ := (compare_lines g hd hd).trans (Nat.add_le_add h₁ h₂)
  have h₄ := multiscale hx hr hl ha h₁
  have h₅ := multiscale hy hr hl hb h₂
  have ht : (g x-g y).natAbs ≤ 96*K*r+(16*K*r+16*K*r)+96*K*r := by
    unfold r at *
    omega
  exact ht.trans_eq (by unfold r; ring)

end AH.Park
