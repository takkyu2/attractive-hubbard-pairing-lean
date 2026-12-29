module

public import Pairing.SourceUnion
public import Pairing.ForcedComparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distributed force determinants with an error proportional to boundary size -/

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

open Census
variable {B : Finset (Label m X)} {κ : Type} [Fintype κ]
  {f h : κ → Point X I (side n)} {j : κ → τ}

local notation "d₀" => Fintype.card I
local notation "H₀" => expense t β Y m

theorem one_log {x y z w q ε d : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hw : w ≠ 0)
    (he : |Real.log z - q| ≤ ε)
    (hd : |Real.log (x^2/y^2) - Real.log (z^2/w^2)| ≤ d) :
    |Real.log x - (q + (Real.log y - Real.log w))| ≤ ε + d/2 := by
  rw [Real.log_div (pow_ne_zero _ hx) (pow_ne_zero _ hy),
    Real.log_div (pow_ne_zero _ hz) (pow_ne_zero _ hw)] at hd
  simp only [Real.log_pow,Nat.cast_ofNat] at hd
  rw [abs_le] at he hd ⊢
  constructor <;> linarith only [he,hd]

include he hk

set_option maxHeartbeats 1400000 in
theorem distributed {K M r : ℕ} {ν H : ℝ} {R : Finset (Coord n)}
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ)
    (ht : 0 < t) (hβ : 0 < β) (hu : 0 < U)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b) (hyb : b ≤ Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) (hgap : GapScales (dt (side n)*(β*U/2)) Y L r)
    (hT : (occupiedSteps T).card ≤ L)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L i)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (ha : (pulled Λ A M₀).det ≠ 0)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hi : isolated δ T' A') (hw' : (spread I T' A' univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hl : ∀ s, (foot I T' (A' s)).card ≤ 4*L)
    (hq : (univ.filter fun i => (pieces Λ₂ A' i).charged).card ≤ K)
    (hx : ∀ i, χ (f i) = 0) (hz : ∀ i, χ (h i) = 0) (gs : Vacancies A' Λ₂ j f h)
    (gq : ∀ i ∉ Set.range j, Clock.Piece.regular (Y^51) (pieces Λ₂ A' i))
    (gS : ShortTiles g b m k t U μ β T' A') :
    (Clock.force M₂ f h).det ≠ 0 ∧
    |Real.log (Clock.force M₂ f h).det - ((∑ i ∈ univ.filter (fun z => z ∉ Set.range j),
      Real.log (pieces Λ₂ A' i).volume) + mainCost δ t U μ β T' A' + exteriorLog M₀ r₁ c₁)| ≤
      accuracy d₀ K M H Y + M * H * degree d₀ * (dt (side n) * (β*U/2)) +
      ((B.card:ℝ)/Y^800)/2 := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  obtain ⟨hs,hm',_⟩ := paid t β (m := m) hd₀ hy (by positivity) (exchange_cost ht hu hβ he₀)
  have hL := band_room ht hu hy hw he hk hgap
  have hd' : 48*degree d₀ ≤ Y := by
    have hI' : (d₀ : ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree
    linarith
  obtain ⟨hr₀,_,_,hμ'⟩ := small_parameters ht hu (dilate_spec ht hu) hn hv hd'
  rw [← hμ] at hμ'
  have hμ₀ := (le_mul_of_one_le_right (abs_nonneg _) hr₀).trans hμ'
  apply Clock.leading (gs.rows hh')
  intro s hs₁
  have hreg := gs.regular hh' hs₁ (one_le_pow₀ hgap.wide) gq
  have hh₀ : Clock.backbone (finePins I T') + Clock.raisedLinks Λ₂ f h s =
      Clock.raisedLinks M₂ f h s := by rw [split_spacetime,Clock.links_add]
  have h₂ := damped (gs.primary s) (masked_links hx hz s) hp' hh' hsim hi ht hu hβ
    hn hv hμ hd' hgap hl hreg
  have hW := transmits g (gs.primary s) hh' hsim hi ht hu hβ hn hv hμ hd' hgap hl hreg gS
    (by linarith) hyb
  obtain ⟨h₃,h₄⟩ := linked_direct (gs.primary s) rfl hh' hsim hi ht hu hβ hn hv hμ hd' hw' hS
    hgap hl hq hreg
  rw [hh₀] at h₂ h₃ h₄ hW
  have hd₂ := source_union g he hk hI ht hβ hμ₀ hbb hyb hL hT (masked_links hx hz s)
    hh hh' hp hp' hr hc hg h₂ hW hd he' ha h₃ hb hB hobs hs
  have hM := (visible g (hobs _ hB.choose_spec)).1.1
  rw [← add_assoc]
  refine ⟨hd₂.1,one_log hd₂.1 hM h₃ ha ?_ (hd₂.2.1.trans ?_)⟩
  · rw [gs.opened_log hh' hs₁,← sub_add_eq_sub_sub,add_assoc ((Fintype.card κ : ℝ) * Real.log s)] at h₄
    convert h₄ using 1
    congr 7
  rw [Fintype.card_coe,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg B.card)).trans_eq (by ring)

end AH.Sweep.Beacon
