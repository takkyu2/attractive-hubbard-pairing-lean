module

public import Pairing.PileJoin
public import Pairing.PileLocal
import Mathlib.Tactic.Positivity

/-! # A product price on one record with an arbitrary number of disjoint regions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {n : ℕ} {T : Record X (side n)} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth (side n) (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => row A
local notation "𝒰" => collect E
local notation "𝒲" => marks 𝒜 𝒰 (key r)

open Beacon Wick.Patch
variable [Fintype C] [∀ c, Fintype (σ c)] {m k a L : ℕ} {S B : C → Finset (Label m X)}
    {i : I}

open Census Census.Group
variable {w D : ℕ} {G : Spectral.Grid δ (side w)} {M K : C → ℕ}
  {R : Finset (Coord n)} {f h : ∀ c, κ c → Point X I (side n)}
local notation "𝓣" => Ticket δ t U μ β i T G
local notation "𝓔" => (fun c => 𝓣 (M c) (K c) L a k D R (S c) (B c) (A c) (E c) (l c) (r c) (f c) (h c))

variable [Nonempty C] [∀ c, Fintype (κ c)] {ν H b' : ℝ} {h₀ : ℕ}
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I
local notation "x₀" => (dt (side n) * (β*U/2))
local notation "T₂" => toggle 𝒲 T

set_option maxHeartbeats 400000 in
theorem pay (he : side n = side m*k) (hk : 0 < k)
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ)
    (ht : 0 < t) (hβ : 0 < β) (hu : 0 < U)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b') (hyb : b'^(D+8) ≤ Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) (hgap : GapScales (dt (side n)*(β*U/2)) Y L h₀)
    (hT : (occupiedSteps T).card ≤ L)
    (hS : duration R (β*scale t U) ≤ H)
    (hm : 0 ≤ Records.mass U β T) (hμ' : μ+U/2 ≤ 0)
    (hg : Collection.apart δ V) (hd : ∀ c b, c ≠ b → Disjoint (V c) (V b))
    (hi : inside V A) (h₁ : ∀ c, 𝓔 c) :
    original δ t U μ β i T ≤
      (∏ c, (∏ j ∈ E c, (pieces Λ (A c) j).volume^2) *
        Real.exp (toll δ t U μ β T (A c) (E c) +
          allowance d₀ (K c) (M c) (Fintype.card (κ c)) (B c).card H Y x₀)) *
        forced δ t U μ β i (row f) (row h) T₂ := by
  have g := join hg hd hi h₁
  have z := g.price he hk hI hsim ht hβ hu hn hv hμ hy hbb hyb hw he₀ hd₀ hgap hT hS hm hμ'
  have hp : 0 ≤ Records.mass U β T₂ := (toggle_clock 𝒲 T).mass_eq U β ▸ hm
  apply z.trans
  refine mul_le_mul_of_nonneg_right ?_ (forced_nn hp)
  rw [volume,prod_mul_distrib,← Real.exp_sum,sum_add_distrib,toll_sum hg hi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _)
  exact add_le_add_right (allowance_sum (B := B) (M := M) (K := K) (d := d₀) (H := H)
    («Y» := Y) (x := x₀) κ) _

end AH.Sweep.Panel.Collection
