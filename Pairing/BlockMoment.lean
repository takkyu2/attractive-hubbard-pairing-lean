module

public import Pairing.Periodize
public import Pairing.SectorWidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic local-number bound from the pair kinetic energy

All the small boxes in a sector are averaged over the auxiliary torus.
The sector decomposition is applied before taking the Gibbs trace.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace Spectral

variable {X Y I : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype I]
  {f : Y → X} {δ : I → Y} {L : ℕ} [NeZero L]
  (g : Grid δ L) (hi : Fintype.card I = 2) (hf : Function.Injective f)
  {A : Op X} (ha : A.IsSymm) (β : ℝ)
local notation "V" => (Fintype.card Y:ℝ)

omit [AddCommGroup Y] in
theorem number_sector (f : Y → X) (k : ℕ) :
    state A β (sector f k) (count f) =
      k * state A β (sector f k) 1 := by
  rw [state,Matrix.mul_assoc,sector_count,Matrix.mul_smul,ev_smul,state_one]

omit [AddCommGroup Y] in
theorem square_sector (f : Y → X) (k : ℕ) :
    state A β (sector f k) (count f * count f) =
      (k:ℝ)^2 * state A β (sector f k) 1 := by
  rw [state,Matrix.mul_assoc,Matrix.mul_assoc,sector_count,Matrix.mul_smul,sector_count,
    Matrix.mul_smul,Matrix.mul_smul,ev_smul,ev_smul,state_one,sq,mul_assoc]

include hf in
theorem cost_comm (δ : I → Y) : Commute (count f) (cost δ f) := by
  rw [commute_iff_eq,cost]
  simp only [Matrix.mul_sum,Matrix.sum_mul,(grad_comm hf _ _).eq]

include g hi hf ha

theorem sector_moment {k : ℕ} (hk : k ≤ Fintype.card Y) :
    state A β (sector f k) (count f * count f) ≤ state A β (sector f k) 1 +
      64 * cap L * V * state A β (sector f k) (cost δ f) := by
  have hv : Fintype.card Y = L^2 :=
    (Fintype.card_congr g.lay.toEquiv).symm.trans ((torus_card I L).trans (by rw [hi]))
  have hn := state_pos ha β (sector f k)
  have hp := cost_pos A ha β (sector f k) δ f
  have hc := cap_pos L
  rw [square_sector]
  by_cases hl : k < 2
  · have h0 : (k:ℝ)^2 ≤ 1 := by exact_mod_cast (show k^2 ≤ 1 from (show k^2 ≤ 1^2 from Nat.pow_le_pow_left (by omega) 2))
    exact (mul_le_of_le_one_left hn h0).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨w,h1,hw,h2,h3⟩ := width_for_sector (not_lt.mp hl) (hk.trans_eq hv)
  have : NeZero w := ⟨by omega⟩
  have he := block_pin g ha β (sector f k) hf hw
  rw [number_sector,hi,hv,Nat.cast_pow] at he
  have h4 : (k:ℝ) * (resistance I (2*w) * (2*(w:ℝ))^2) ≤ 32 * cap L * (L:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (cap_mono hi hw)
      (by positivity : 0 ≤ (k:ℝ)*(w:ℝ)^2),mul_le_mul_of_nonneg_left h3 hc.le]
  rw [hv,Nat.cast_pow]
  linarith only [hn, mul_le_mul_of_nonneg_right h4 hp,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hn)]

theorem moment :
    ev A β (count f * count f) ≤ 1 + 64 * cap L * V * ev A β (cost δ f) := by
  have he := sum_le_sum (s := range (Fintype.card Y + 1))
    fun k h => sector_moment g hi hf ha β (Nat.le_of_lt_succ (mem_range.mp h))
  have hd (B : Op X) (hb : Commute (count f) B) :
      ∑ k ∈ range (Fintype.card Y + 1), state A β (sector f k) B = ev A β B := by
    simp only [state,← ev_sum,decompose f hb]
  rw [sum_add_distrib,← Finset.mul_sum,
    hd _ ((Commute.refl _).mul_right (Commute.refl _)),hd _ (Commute.one_right _),
    hd _ (cost_comm hf δ),ev_one ha] at he
  exact he

end AH.Block
