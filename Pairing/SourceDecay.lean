module

public import Pairing.SlicedDecay
public import Pairing.ExtendedScreen
public import Pairing.CapDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exponential decay across an arbitrary array with individually bounded long links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U
local notation "P₀" => envelope (length (m := m) g) Y

local notation "P₂" => envelope (length (m := m) g) b
variable {W : SqR (Point X I (side n))}

def ShortTiles (b : ℝ) (m k : ℕ) (t U μ β : ℝ) (T : Record X (side n))
    (A : σ → Clock.Placed (Depth (side n) (width X I)) X) : Prop :=
  let H := lines δ t U μ β T
  ∀ s, ∀ i j : ((A s).tile H).Port,
    b ^ length g (labelAt (n := n) (I := I) m k ((A s).target H i))
        (labelAt (n := n) (I := I) m k ((A s).source H j)) ≤ dilate t U

def Transmits (b : ℝ) (m k : ℕ) (t U μ β : ℝ) (T : Record X (side n))
    (A : σ → Clock.Placed (Depth (side n) (width X I)) X)
    (W : SqR (Point X I (side n))) : Prop :=
  let H := lines δ t U μ β T
  ∀ i j, |(pulled H A W)⁻¹ i j| * (b^10)^length g
    (labelAt (n := n) (I := I) m k (position H A i))
    (labelAt (n := n) (I := I) m k (origin H A j)) ≤ 2 * dilate t U ^ 163

omit [Fintype σ] [LinearOrder σ] in
theorem short_weight (hs : ShortTiles g b m k t U μ β T A)
    (hb : 1 ≤ b) (hy : b ≤ Y) (z : Label m X) :
    Moderate δ T t U μ β A (fun u => (b^10)^length g (π₀ u) z) (Y^10) := by
  have hpos := zero_lt_one.trans_le hb
  have h {u v : Point X I (side n)} (h : b^length g (π₀ u) (π₀ v) ≤ Y) :
      (b^10)^length g (π₀ u) z ≤ Y^10 * (b^10)^length g (π₀ v) z := by
    apply (pow_le_pow_right₀ (one_le_pow₀ hb) (length_triangle g _ (π₀ v) _)).trans
    rw [pow_add,← pow_mul,mul_comm 10,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 10) (by positivity)
  refine ⟨fun _ => by positivity,fun s i j => h (hs s i j),fun u v hp => h ?_⟩
  exact (pow_le_pow_right₀ hb (pulse_span g hp)).trans ((pow_one _).le.trans hy)

open Census
local notation "d₀" => Fintype.card I

theorem transmits {h : ℕ} {ν : ℝ}
    (hc : PrimaryChange A Λ W) (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ s, Clock.Piece.regular (Y^51) (pieces W A s))
    (hs : ShortTiles g b m k t U μ β T A) (hb : 1 ≤ b) (hy : b ≤ Y) :
    Transmits g b m k t U μ β T A (ℬ + W) := by
  intro i j
  have hx := linked_inverse hc hh hd' hi ht hU hβ hn hv hμ hd hg hl (fun _ => hq)
    (short_weight g hs hb hy (π₀ (r₁ j))) (recode Λ W A i) (recode Λ W A j)
  rw [recode_position,recode_origin,← recode_inv,length_zero,pow_zero,mul_one] at hx
  exact hx

end AH.Sweep.Beacon
