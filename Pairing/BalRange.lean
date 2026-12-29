module

public import Pairing.BalRatio
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prices of self and cross contacts from the perimeter tests -/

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

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "Q₀" => (Matrix.map (A⁻¹) abs)
local notation "a₀" => (1/Y^1500)
local notation "th" => (h = head δ ∨ h = tail δ)

local notation "Lt" => (fun z : S => edgeMeasure (tail δ) t β k T (Subtype.val z))
local notation "Rt" => (fun z : S => edgeMeasure (head δ) t β k T (Subtype.val z))
local notation "fee" => (a₀ * defectLimit t β m * 393216)

variable {B : Finset (Label m X)} {s : ℕ}
local notation "Lb" => (fun z : B => edgeMeasure (tail δ) t β k T (Subtype.val z))

variable (G : Lookout δ t β b Y k d T A A' u v u' v' χ S)

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem rate_short (hb : 1 ≤ b) {j : ℕ} (hs : s ≤ j) :
    rate b j ≤ 1/b^s := by
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hb hs).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))))

include G

theorem Lookout.shade :
    Shade A A' u v u' v' (across Lt) (across Rt) fee := by
  obtain ⟨hy,hd,_⟩ := G.ready
  apply G.cover.shade G.old G.new G.major
    (fun _ => (edgeMeasure_contact G.ht G.hβ _ _).nn)
    (fun _ => (edgeMeasure_contact G.ht G.hβ _ _).nn) G.left G.right G.place G.charge
    (by positivity) hd
  intro x y
  exact (rate_short G.hb (Nat.zero_le (d x y))).trans_eq (by simp)

theorem Lookout.range (hx : (S.card:ℝ) ≤ Y) (hz : (B.card:ℝ) ≤ Y)
    (hs : ∀ x ∈ S, ∀ y ∈ B, s ≤ d x y) :
    tension (across Lb) (across Rt) Q₀ ≤ Y^413/b^s := by
  have hy := G.ready.1
  have hb := G.hb
  unfold across
  rw [tension_left]
  calc
    _ ≤ ∑ _y : B, ∑ _x : S, Y^411 * (1/b^s) := by
      apply sum_le_sum
      intro y _
      rw [tension_right]
      exact sum_le_sum fun x _ => (G.tensions x y).trans (mul_le_mul_of_nonneg_left
        (rate_short hb (hs _ x.property _ y.property)) (by positivity))
    _ = (B.card:ℝ)*((S.card:ℝ)*(Y^411*(1/b^s))) := by
      simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ Y*(Y*(Y^411*(1/b^s))) := by gcongr
    _ = _ := by ring

theorem Lookout.within (hx : (S.card:ℝ) ≤ Y) :
    tension (across Lt) (across Rt) Q₀ ≤ Y^413 := by
  simpa using G.range hx hx (s := 0) (fun _ _ _ _ => Nat.zero_le _)

end AH.Sweep.Beacon
