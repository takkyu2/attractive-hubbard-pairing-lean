module

public import Pairing.MosaicExit
public import Pairing.TrioUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical escape law for all scan offsets and all allowed gap scales -/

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
local notation "N₆" => AH.side n'
local notation "σ₆" => samples δ t U μ β i N₆

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)
local notation "𝒲₉" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B x))
local notation "𝒳₉" => Parcel.blot δ (𝑎₅ B) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved V 𝒲₉
local notation "𝑓₉" => (F.cut j₁ false)
local notation "𝑔₉" => (F.cut j₂ true)

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}
local notation "𝒬₈" => escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B) F j₁ j₂ z₀ L'
local notation "𝑒₉" => (Real.exp (-(m:ℝ)))
local notation "𝜌₉" => (tighten p)
local notation "𝛥₉" => (4*𝑒₉ ≤ 𝜌₉^(B+1))

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₄" => (rimMax 𝑑₄ M 𝘌₁)
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)
local notation "𝘌₆" => (Trio.Sampled δ (𝑎₅ B) t U μ β η q i G A' K q' W' M A₀ 𝘌₄ m' N₆)
local notation "𝘌₇" => (F.Aligned A' K q' W' m' k')
local notation "𝘌₈" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 b' j₁ j₂ K L' h' a m' k' Z₁)

set_option maxHeartbeats 900000 in
theorem physical_exit [Fintype C] (h : 𝑮₅) (ha : a+2 ≤ 4*w)
    (hw : ∀ c, (𝑎₅ B c).card ≤ M) (hz : 𝘌₅ ≤ Z₁)
    (h₀ : Buffer m w) (hH : 𝘌₀ ≤ 8*(w:ℝ)^2) (hν : ν*𝘌₀+97 ≤ (m:ℝ))
    (hg : Growth d b₀) (hm : r+pad m+1+1 ≤ B)
    (hB : B ≤ K₀+pad m) (hs : bulk b₀ (K₀+1)*(m:ℝ)^2 ≤ Real.exp m)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : 8*q ≤ 𝜌₉^(B+10)) (he : 𝛥₉)
    (h₁ : 𝘌₆) (hn : N₆ = l'+l') (z : 𝘌₇) (ht : 𝘌₈)
    (hl : 𝑓₉ ≤ z₀) (hr : z₀ ≤ 𝑔₉) (hv : F.rows V₆ ⊆ V) (hV : V.card ≤ A₀) :
    Rare ((σ₆).law h₁.mass.positive) d
      (fun T => univ.filter fun x => obstruction 𝒳₉ T x ∨ 𝒬₈ T x) p := by
  have ht₀ := ht.bounds
  have hc (s : ℕ) := h₁.prices.flight (s := s) ht₀.ht ht₀.hu ht₀.hgap ht₀.hI hν
  have h₃ := z.total
  subst p₀
  exact A.exit_rare o G h ht h₀ hH hw ha hm hl hr hv
    ((Nat.add_le_add_left z.rows _).trans hz) z.rows (fun s hs => hc s hs)
    h₁.mass (h₁.stage _ hn) hg hB hs h₁.parcels hn hV hp hq hq' he

end Atlas

end AH.Mosaic
