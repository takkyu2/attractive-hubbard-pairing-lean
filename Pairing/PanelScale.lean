module

public import Pairing.WindowSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The expansion parameters on the strong coupling scale -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Panel
open Census Census.Group

variable {d : ℕ} {ν y t U β : ℝ}

def degree (d : ℕ) : ℝ := 2*(d:ℝ)+1
def localCeiling (d : ℕ) (y : ℝ) := 24*degree d/y^99
def accuracy (d m M : ℕ) (E y : ℝ) :=
  96*degree d*m/y^48 + 576*(degree d)^3*M*E/y^98

theorem degree_one (d : ℕ) : 1 ≤ degree d := by unfold degree; simp

theorem small_parameters (ht : 0 < t) (hU : 0 < U) (hy : y^100 = U/t)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hd : 48*degree d ≤ y) :
    1 ≤ y^51 ∧ 12/y^99 ≤ 1 ∧ 2 * (y^51 * localCeiling d y) ≤ 1 ∧
    |chem d t U ν+U/2| * y^51 ≤ t := by
  have hm := degree_one d
  have h₁ : 1 ≤ y := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hu (k : ℕ) (hk : 1 ≤ k) : 48*degree d ≤ y^k :=
    hd.trans ((pow_one y).symm.le.trans (pow_le_pow_right₀ h₁ hk))
  refine ⟨one_le_pow₀ h₁, (div_le_one (by positivity)).mpr (by linarith only [hm,hu 99 (by decide)]),
    ?_,?_⟩
  · rw [localCeiling,show 2 * (y^51 * (24*degree d/y^99)) = 48*degree d/y^48 by field_simp; ring]
    exact (div_le_one (by positivity)).mpr (hu 48 (by decide))
  have hb : |ν-4*(d:ℝ)| ≤ y^49 := by
    apply le_trans _ (hu _ (by decide))
    unfold degree
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh : chem d t U ν + U/2 = (ν-4*(d:ℝ))*(t/y^100) := by
    rw [chem,scale,hy]
    field_simp; ring
  rw [hh,abs_mul,abs_of_pos (by positivity : 0 < t/y^100)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ t/y^100)) (by positivity : 0 ≤ y^51))
  exact le_of_eq (by field_simp)

variable {X I : Type} [Fintype I] {N L h M m n : ℕ} {E : ℝ}

theorem local_charge (ht : 0 < t) (hb : 0 < β) (hy : y^100 = U/t)
    (hg : GapScales (dt N*(β*U/2)) y L h)
    {D : Finset (Fin N × X)} (hs : D.card ≤ 4*L) :
    charge I t β D ≤ localCeiling (Fintype.card I) y := by
  have hl : (D.card:ℝ) ≤ 4*L := by exact_mod_cast hs
  rw [charge,Nat.cast_mul]
  have hh : (↑(2 * Fintype.card I + 1 : ℕ) : ℝ) = degree (Fintype.card I) := by
    unfold degree; push_cast; rfl
  have hd := zero_le_one.trans (degree_one (Fintype.card I))
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  rw [hh]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hd) (by positivity))
  apply le_trans _ (le_of_eq (show 4 * degree (Fintype.card I) * (6 / y^99) =
    localCeiling (Fintype.card I) y by unfold localCeiling; ring))
  rw [show 4*L * degree (Fintype.card I) * (dt N*β*t) =
    4 * degree (Fintype.card I) * ((L:ℝ)*(dt N*β*t)) by ring]
  exact mul_le_mul_of_nonneg_left (used_tick ht hy hg) (by positivity)

theorem whole_charge (ht : 0 < t) (hb : 0 < β) (hU : 0 < U) (hy : y^100 = U/t)
    {S : Finset (Coord n)} {D : Finset (Fin (side n) × X)}
    (hs : D.card ≤ M*S.card) (he : duration S (β*scale t U) ≤ E) :
    charge I t β D ≤ M * E * degree (Fintype.card I) * y^100 / 2 := by
  have h₀ : 0 ≤ dt (side n) := by unfold dt; positivity
  have hd := zero_le_one.trans (degree_one (Fintype.card I))
  have hh : (D.card:ℝ) ≤ M*(S.card:ℝ) := by exact_mod_cast hs
  rw [charge,hy,degree]
  push_cast
  calc
    _ ≤ M * (S.card:ℝ) * (2 * Fintype.card I + 1) * (dt (side n) * β * t) := by gcongr
    _ = M * duration S (β*scale t U) * (2 * Fintype.card I + 1) * (U/t) / 2 := by
      unfold duration scale
      field_simp
    _ ≤ _ := by gcongr

theorem combine_cost (hy : 1 ≤ y) (d m M : ℕ) (E : ℝ) :
    4 * y^51 * m * localCeiling d y +
      2 * (localCeiling d y)^2 * (M * E * degree d * y^100 / 2) = accuracy d m M E y := by
  have hp := zero_lt_one.trans_le hy
  unfold accuracy localCeiling
  field_simp; ring

end AH.Sweep.Panel
