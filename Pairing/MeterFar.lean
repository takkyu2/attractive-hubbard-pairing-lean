module

public import Pairing.MeterRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A gain for two probes outside a distant edit -/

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
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "E₀" => boosted t β Y m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "Q₂" => (Matrix.map (A'⁻¹-A⁻¹) abs)
local notation "W₀" => envelope d b
local notation "P₀" => dialPad f t β m k T
local notation "P₁" => dialPad h t β m k T
local notation "tf" => (f = head δ ∨ f = tail δ)
local notation "th" => (h = head δ ∨ h = tail δ)

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

omit G [Fintype I] [Fintype X] [AddCommGroup X] in
theorem remote_rate {i j s : ℕ} (hb : 256 ≤ b) (hk : s + 2*i ≤ j) :
    rate b j ≤ 1/b^s * rate b i := by
  have hp : 0 < b := by linarith
  refine (rate_upper hp _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (rate_lower hb i) (by positivity)))
  rw [div_mul_div_comm,one_mul,← pow_add]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ b) hk)

theorem Gallery.remote (hf : tf) (hh : th) {s : ℕ}
    (hx : ∀ i, π₁ (v i) ≠ x) (hy : ∀ j, π₁ (u j) ≠ y)
    (hs : ∀ z ∈ S, s + 2*d x y ≤ d x z) (hw : ∑ z, W₀ z y ≤ 768) :
    |(P₀ᵀ * Q₂ * P₁) x y| ≤ E₀*(1/b^s * W₀ x y) := by
  obtain ⟨hb,_,he,hl,_⟩ := G.pos
  have hr := (G.read hf hh).2
  obtain ⟨_,_,_,hv⟩ := G.incident hf hh
  have h₀ := (bank_charge G.hy hl G.spacing).1
  have hj := (bank_operating G.hy hl G.spacing).2.2.1
  apply le_trans _ (mul_le_mul_of_nonneg_right hj
    (mul_nonneg (by positivity : 0 ≤ 1/b^s) (G.major.nn.pos x y)))
  apply G.cover.far G.old G.new G.regular G.compare.1 G.major (G.pad hf) (G.pad hh)
    h₀ G.faces hv hr (by positivity) (by positivity) (by positivity) _ _ _ hw
  · rintro _ hi ⟨i,rfl⟩
    exact hx i ((G.pad hf).atSite _ _ hi)
  · intro z hz he'
    rw [← G.cover.rs] at he'
    obtain ⟨j,rfl⟩ := he'
    exact hy j ((G.pad hh).atSite _ _ hz)
  intro i hi
  obtain ⟨z,hz,_⟩ := G.left i hi
  rw [← hz]
  exact remote_rate G.hb (hs z.val z.property)

end AH.Sweep.Beacon
