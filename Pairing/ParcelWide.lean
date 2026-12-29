module

public import Pairing.ParcelUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalized law of the obstructed parcels with individual radii -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology Sweep.Beacon Veil

variable {X I C B : Type} [AddCommGroup X] [Fintype X] [Fintype I]
  {δ : I → X} {Y : C → Finset X} {n K M L h N A₀ A₁ m' l : ℕ}
  {t U μ β ν η E D q : ℝ} {i : I} {G : Spectral.Grid δ (side l)}

variable [Fintype B] {m k b : ℕ} {S P : Finset (Coord n)} {A : B → Bin n}
  {V : Finset (Fin (side n))} {Z' : C → Finset (Label m' X)} {d : C → C → ℕ}
local notation "τ₄" => (β*scale t U)
local notation "N₄" => side n
local notation "σ₄" => samples δ t U μ β i N₄
local notation "𝓡₄" => (Simultaneous δ Y t U μ β η E D q i G K A₀ A₁ m' N₄ B)

def blot (δ : I → X) (Y : C → Finset X) (t U μ β η : ℝ) (i : I)
    (G : Spectral.Grid δ (side l)) (K L h k : ℕ) (S : Finset (Coord n)) (A : B → Bin n)
    (P : Finset (Coord n)) (V : Finset (Fin (side n))) (Z' : C → Finset (Label m' X))
    (T : Record X (side n)) (c : C) (a : ℕ) :=
  unavailable (home (Y c)) δ (fun _ => ()) () S A P V T K L h t U μ β η i G k (Z' c) a

local notation "𝓧₄" => blot δ Y t U μ β η i G K L h k S A P V Z'

theorem Simultaneous.wide (h₀ : 𝓡₄)
    (hm : ScaledMass δ t U μ β i N₄) (hq : 0 ≤ q)
    (hg : GapScales (dt N₄*(β*U/2)) (dilate t U) L h) (hn : N₄ = m+m)
    (hb : Band S (fun _ : Unit => A) τ₄ E D (2^K))
    (hp : ((2:ℝ)^K)^2 * duration (S ∩ P) τ₄ ≤ 1)
    (hv : V.card ≤ A₀) (he : N₄ = side m'*k) (hk : 0 < k)
    (hz : ∀ c, (Z' c).card ≤ A₁)
    (hs : ∀ (W : Finset C) (r : ↥W → ℕ), (∀ j, 0 < r j) → spread d b r →
      Separate δ (fun j : ↥W => Y j.val) ∧
      Sweep.Beacon.spaced G (fun j : ↥W => Z' j.val) r) :
    Wide ((σ₄).law hm.positive) d b 𝓧₄ (8*q) := by
  intro W hW r hr hr'
  let _ : Nonempty ↥W := hW.to_subtype
  have ha : 0 < ∑ j, r j := sum_pos (fun j _ => hr j) univ_nonempty
  obtain ⟨h₁,h₂⟩ := hs W r hr hr'
  let f := fun T => ∀ j : ↥W, 𝓧₄ T j.val (r j)
  rw [show 8*q = 2*(1:ℝ)*(4*q) by ring]
  refine hm.joint f ha (by norm_num) (by positivity) ?_
  rw [one_mul]
  exact h₀ W hW h₁ L h hg n m k S A P V r Z' (univ.filter f) rfl hn hb hp hv he hk
    h₂ hz hr (fun _ ht => (mem_filter.mp ht).2)

end AH.Census.Group.Parcel
