module

public import Pairing.MosaicScatter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From individual flight covers to the normalized simultaneous escape estimate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "x₀" => (m:ℝ)
local notation "a₀" => (w:ℝ)

open Records Census.Group GibbsTrace
variable {t U μ β ν p a : ℝ} {i : I} {N : ℕ} {P : Record X N → C → Prop}
local notation "p₀" => Real.exp (-(200*x₀))
local notation "e₀" => Real.exp x₀
local notation "u₇" => Real.exp (-x₀)
local notation "𝓩" => Z δ t U μ β
local notation "𝑯" => (Buffer m a₀)
local notation "𝑲" => (bulk B (K+1)*x₀^2)

open Sweep Collection
variable [Fintype C] {Z : Type} [Fintype Z] {l n' m' : ℕ}
    {R' : Finset (AH.Coord n')} {D : Z → Bin n'} {L' h₀ a' k' D' M K' : ℕ} {b' : ℝ}
    {G : Spectral.Grid δ (AH.side l)} {V : C → Finset X} {W : Finset (Z × Z)}
    {Q : Record X (AH.side n') → C → Prop}
local notation "𝐸₄" => Record X (AH.side n')
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d'
local notation "𝐺₄" => ScaledMass δ t U μ β i (AH.side n')
local notation "𝑋₄" => samples δ t U μ β i (AH.side n')
local notation "𝐵₄" => Bounds δ t U μ β ν H b' R' L' h₀ a' m' k' D'
local notation "𝐹₄" => FlightCover δ t U μ β H i G M K' L' a' k' D' m' R'

omit [Fintype C] [NeZero w] [Fintype Z] in
theorem flight_down {Y : Finset X} {E F : Finset 𝐸₄}
    (h : 𝐹₄ Y D W p E) (he : F ⊆ E) : 𝐹₄ Y D W p F := by
  obtain ⟨s,t',S,T,P',hh,hg,hf⟩ := h
  exact ⟨s,t',S,T,P',hh,hg,fun _ hx => hf _ (he hx)⟩

theorem losses (h : Mesh (AH.side l) n (4*w)) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hg : Growth d' B) (hm : 𝑯) (hr : r ≤ K+pad m) (hs : 𝑲 ≤ e₀)
    (h₀ : 0 ≤ H) (ht : H ≤ 8*a₀^2) (hb : 𝐵₄) (hz : 𝐺₄)
    (hw : fills R' D) (hp : stageBudget δ t U μ β i (AH.side n'))
    (hf : ∀ c, 𝐹₄ (𝑎₅ r c) D W p₀ (univ.filter fun T => Q T c)) :
    UniformTest ((𝑋₄).law hz.positive) d' r Q (2*2*u₇) := by
  refine batch hz (by norm_num) (Real.exp_pos _).le ?_
  intro S hS hD
  let V' (c : ↥S) := 𝑎₅ r c.val
  let E := univ.filter fun T => ∀ c ∈ S, Q T c
  have hh := A.scatter G o h hd hi hg hb.hI hm.unit hr hD
  have he (c : ↥S) : 𝐹₄ (V' c) D W p₀ E := flight_down (hf c.val)
    fun _ hT => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hT).2 _ c.property⟩
  let _ : Nonempty ↥S := hS.to_subtype
  refine (hb.loss hh.apart hh.disj hw hh.live
    (fun _ => (Real.exp_pos _).le) hp he).trans ?_
  rw [mul_comm _ (2*𝓩)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Z_pos ..).le)
  rw [← Fintype.card_coe S,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun c _ => ?_
  exact hm.bill hb.hI h₀ ht (by positivity) (hm.small_volume hb.hI hs (hh.small c))

end Atlas

end AH.Mosaic
