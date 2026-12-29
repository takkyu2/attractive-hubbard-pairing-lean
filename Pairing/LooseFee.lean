module

public import Pairing.LooseSetup
public import Pairing.LooseLimit
public import Pairing.DistributedCuts
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A small boundary charge at the read-test normalization -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}
local notation "E₀" => boosted t β Y m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "a₀" => (1/Y^1500)
local notation "H₀" => (8*E₀)
local notation "th" => (h = head δ ∨ h = tail δ)
local notation "𝒢" => Gallery δ t β b Y k d T A A' u v u' v' χ S

theorem small_fee {a H : ℝ} (hy : 1024 ≤ Y) (ha : a ≤ 1/Y^1300)
    (hh : 0 ≤ H) (hh' : H ≤ Y^410) :
    4*(a*(H*393216)) ≤ 1/Y^800 := by
  have hp : 1 ≤ Y := by linarith
  have hc : (4:ℝ)*393216 ≤ Y^90 := by
    refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : 3 ≤ 90))
    exact le_trans (by norm_num : (4:ℝ)*393216 ≤ 1024^3)
      (pow_le_pow_left₀ (by norm_num) hy _)
  calc
    _ ≤ 4*((1/Y^1300)*(Y^410*393216)) := by gcongr
    _ = 4*393216 / Y^890 := by field_simp
    _ ≤ Y^90 / Y^890 := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

theorem Gallery.fee (G : 𝒢) :
    A'.det ≠ 0 ∧ |exteriorLog A' u' v' - exteriorLog A u v| ≤ ((S.card:ℝ)/Y^800)/2 := by
  obtain ⟨_,hy,he,hl,hd⟩ := G.pos
  obtain ⟨hm,hz,_⟩ := G.compare
  have hb : a₀ * defectLimit t β m * 393216 ≤ 1/Y^1300 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2*a₀)).trans (bank_charge G.hy hl G.spacing).2
  have hf := small_fee G.hy hb (by positivity : 0 ≤ H₀)
    ((le_add_of_nonneg_right he.le).trans (boost_hi G.hy hl G.spacing).2.2)
  rw [Real.log_div (pow_ne_zero _ hm) (pow_ne_zero _ G.regular),
    Real.log_div (pow_ne_zero _ G.new) (pow_ne_zero _ G.old),Fintype.card_coe] at hz
  simp only [Real.log_pow,Nat.cast_ofNat] at hz
  have he' := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) S.card)
  rw [show 1/Y^800 * (S.card:ℝ) = S.card/Y^800 by ring] at he'
  refine ⟨hm,?_⟩
  unfold exteriorLog
  rw [abs_le] at hz ⊢
  constructor <;> linarith only [hz,he']

end AH.Sweep.Beacon
