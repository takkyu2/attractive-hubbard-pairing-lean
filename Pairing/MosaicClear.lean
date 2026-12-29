module

public import Pairing.MosaicBlot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One obstruction test supplies all interior measurement cuts in a parcel -/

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
local notation "𝓦₆" => (fun x => rimLabels δ m' k' d₀ r₀ (𝑎₅ B x))
local notation "𝓧₆" => Parcel.blot δ (𝑎₅ B) t U μ β η i G K L' h' k' S₀ D P V 𝓦₆

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "𝕰₆" => (Parcel.home (𝑎₅ B c))
local notation "𝕱₆" => (fun _ : ↥(𝑎₅ B c) => ())
local notation "𝕲₆" => (Survey 𝕰₆ δ 𝕱₆ S₀ D t U μ β ν η K M L' h' H D₀ R₀ s₁ s₂ m' k' a Z₁ b')
local notation "V₆" => Fintype.card X
local notation "𝕴₆" => (slab m' k' s₁.val (s₂.val+2*V₆) (𝑎₅ r c))
local notation "𝕺₆" => (rimLabels δ m' k' d₀ r₀ (𝑎₅ B c))

omit [NeZero w] in
theorem equipped (ht : ¬obstruction 𝓧₆ T c) :
    Equipped 𝕰₆ δ 𝕱₆ () S₀ D P V T K L' h' t U β η :=
  Classical.byContradiction fun hn => ht ⟨1,by decide,.inl ⟨rfl,hn⟩⟩

theorem clear (h : 𝑮₅) (z : 𝕲₆) (ht : ¬obstruction 𝓧₆ T c)
    (ha : a+2 ≤ 4*w) (hb : r+1 ≤ B) (hd : guardsTime D L' a u₁ u₂)
    (hu : u₁.val+k' ≤ s₁.val) (hv : s₂.val+2*V₆+k' ≤ u₂.val)
    (h₀ : d₀ ≤ r₀) (hr : r₀ < N₆)
    (hs : ∀ v : Fin N₆, Wire.zIndex n' v ∈ S₀ → d₀ ≤ v.val ∧ v.val ≤ r₀)
    (hc₁ : central (D b₁) L' s₁) (hc₂ : central (D b₂) L' s₂)
    (hp : (D b₁).indices ⊆ P) (hp' : (D b₂).indices ⊆ P)
    (hn : b₁ ≠ b₂) (hz : z₀ ∈ V)
    (h₁ : faceRows V₆ s₁ ⊆ V) (h₂ : faceRows V₆ s₂ ⊆ V) :
    Ready 𝕰₆ δ 𝕱₆ () S₀ D t U μ β η K L' h' i G b₁ b₂ s₁ s₂ z₀ k' a 𝕴₆ 𝕺₆ T := by
  obtain ⟨x,hx⟩ := A.area_live G o h A.measure B c
  exact Classical.byContradiction fun hn' => ht (z.unavailable (A.room o G h ha hb c)
    hd hu hv h₀ hr ⟨⟨x,hx⟩,rfl⟩ hs hc₁ hc₂ hp hp' hn hz h₁ h₂ hn')

end Atlas

end AH.Mosaic
