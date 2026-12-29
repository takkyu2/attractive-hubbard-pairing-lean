module

public import Pairing.MosaicRadii
public import Pairing.ParcelWide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform rare-event cover for unavailable regions on the electronic ensemble -/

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
local notation "𝑑₄" => Fintype.card I

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
local notation "τ₆" => (β*scale t U)
local notation "N₆" => AH.side n'
local notation "σ₆" => samples δ t U μ β i N₆
local notation "𝓡₆" => (Parcel.Simultaneous δ (𝑎₅ B) t U μ β η E D₀ q i G K A₀ A₁ m' N₆ Z)
local notation "𝓦₆" => (fun x => rimLabels δ m' k' d₀ r₀ (𝑎₅ B x))
local notation "𝓧₆" => Parcel.blot δ (𝑎₅ B) t U μ β η i G K L' h' k' S₀ D P V 𝓦₆

def rimMax (d M j : ℕ) := j * (M*(2*d+1) + M*(2*d+1))

omit [NeZero w] in
theorem rim_bound (hw : ∀ c, (𝑎₅ B c).card ≤ M) (hj : r₀/k'+1-d₀/k' ≤ j) (c : C) :
    (𝓦₆ c).card ≤ rimMax 𝑑₄ M j :=
  (rim_card (home_width (hw c))).trans (Nat.mul_le_mul_right _ hj)

omit [NeZero w] in
theorem obstruction_rare [Fintype C] (h : 𝑮₅) (h₀ : 𝓡₆)
    (hm : ScaledMass δ t U μ β i N₆) (hq : 0 ≤ q)
    (hg : GapScales (dt N₆*(β*U/2)) (dilate t U) L' h') (hn : N₆ = l'+l')
    (hb : Band S₀ (fun _ : Unit => D) τ₆ E D₀ (2^K))
    (hp : ((2:ℝ)^K)^2 * Census.duration (S₀ ∩ P) τ₆ ≤ 1)
    (hv : V.card ≤ A₀) (he : N₆ = AH.side m'*k') (hk : 0 < k')
    (hw : ∀ c, (𝑎₅ B c).card ≤ M) (hj : r₀/k'+1-d₀/k' ≤ j)
    (hz : rimMax 𝑑₄ M j ≤ A₁) (hp' : 0 ≤ p) (hq' : 8*q ≤ p^(B+10)) :
    Rare ((σ₆).law hm.positive) d (fun T => univ.filter (obstruction 𝓧₆ T)) p := by
  refine (h₀.wide hm hq hg hn hb hp hv he hk (Z' := 𝓦₆)
    (fun c => (A.rim_bound o G hw hj c).trans hz) (d := d) (b := B+10) ?_).rare
    (by omega) (by positivity) hp' hq'
  intro W r hr hs
  exact ⟨A.parcels o G h (spread_disks hr hs), A.rim_spaced o G h hr hs⟩

end Atlas

end AH.Mosaic
