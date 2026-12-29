module

public import Pairing.BalGate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior cost of a single local edit with pre-existing cuts -/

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
local notation "th" => (h = head δ ∨ h = tail δ)


variable (G : Lookout δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Lookout.exterior :
    A'.det ≠ 0 ∧ |exteriorLog A' u' v' - exteriorLog A u v| ≤ ((S.card:ℝ)/Y^800)/2 := by
  obtain ⟨hy,hd,ha,hb⟩ := G.ready
  obtain ⟨hf,hs,_⟩ := enough_room G.hy ha hb
  have h := G.cover.compare_all G.old G.new G.regular G.major Subtype.val_injective
    (fun _ => (edgeMeasure_contact G.ht G.hβ _ _).nn)
    (fun _ => (edgeMeasure_contact G.ht G.hβ _ _).nn) G.left G.right G.place G.charge
    (by positivity) hd (by positivity : 0 ≤ Y^411) (fun x y => G.tensions x y) hs
  obtain ⟨hm,hz,_⟩ := h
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
