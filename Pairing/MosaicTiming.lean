module

public import Pairing.TrioBands
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prepared cuts and exact labelled time widths for every active pair -/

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

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "𝕰₆" => (Parcel.home (𝑎₅ B c))
local notation "𝕱₆" => (fun _ : ↥(𝑎₅ B c) => ())
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒯₉" => (F.Timing δ t U μ β ν η H D₀ R₀ b' j₁ j₂ K L' h' a m' k' Z₁)
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)
local notation "𝒲₉" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B x))
local notation "𝒳₉" => Parcel.blot δ (𝑎₅ B) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved V 𝒲₉
local notation "𝒱₉" => (rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B c))
local notation "𝑙₉" => (F.cut k₁ false)
local notation "𝑟₉" => (F.cut k₂ true)
local notation "𝒢₉" => (slab m' k' (Fin.val 𝑙₉) ((Fin.val 𝑟₉)+2*V₆) (𝑎₅ r c))
local notation "ℬ₉" => (widthBound 𝑑₄ w r+F.strips k' ≤ Z₁)

theorem monitored (h : 𝑮₅) (z : 𝒯₉) (ht : ¬obstruction 𝒳₉ T c)
    (hw : (𝑎₅ B c).card ≤ M) (ha : a+2 ≤ 4*w) (hb : r+1 ≤ B)
    (hi : j₁ ≤ k₁) (hj : k₂ ≤ j₂) (hk : k₁ ≤ k₂)
    (hv : F.rows V₆ ⊆ V) (hz : z₀ ∈ V) :
    Ready 𝕰₆ δ 𝕱₆ () 𝒮₉ 𝒟₉ t U μ β η K L' h' i G (k₁,some false) (k₂,some true)
      𝑙₉ 𝑟₉ z₀ k' a 𝒢₉ 𝒱₉ T := by
  have hs := (z.survey (e := 𝕰₆) i (home_width hw)).retime (F.across hk).le
  obtain ⟨u,v,hd,hu,hv'⟩ := F.inner z.shelter hi hj
  obtain ⟨h₀,hr⟩ := F.range_live j₁
  exact A.clear o G h hs ht ha hb hd hu hv' h₀ hr (fun _ => F.in_range)
    (F.centered z.reserve _ _) (F.centered z.reserve _ _) (F.reserved_in _ _)
    (F.reserved_in _ _) (by simp) hz ((F.faces ..).trans hv) ((F.faces ..).trans hv)

omit [NeZero w] in
theorem visible_span (h : 𝑮₅) (z : 𝒯₉) (hw : ℬ₉)
    (hi : j₁ ≤ k₁) (hj : k₂ ≤ j₂) (hl : 𝑙₉ < z₀) (hr : z₀ ≤ 𝑟₉) :
    Sight G (𝑎₅ r c) 𝑙₉ 𝑟₉ z₀ (F.ratio k₁ k₂) 𝒢₉ k' Z₁ := by
  have hs := F.inner z.shelter hi hj
  have hk : k₁ ≤ k₂ := by
    by_contra! he
    have ho := F.earlier he
    have hf := F.finish k₂
    have hb := Fin.lt_def.mp (hl.trans_le hr)
    rw [F.start] at hb
    omega
  exact A.sight o G h z.bounds.he z.bounds.hk hl hr (F.gap hk)
    ((Nat.add_le_add_right (Fin.le_def.mp (F.lower hj true)) _).trans_lt z.safe)
    ((Nat.add_le_add_left (F.bands hs) _).trans hw)

end Atlas

end AH.Mosaic
