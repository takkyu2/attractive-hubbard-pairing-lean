module

public import Pairing.SlabRim
public import Pairing.SlabWidth
import Mathlib.Tactic.Linarith

/-! # A padded box, a prepared scan and visible exterior labels suffice for all occupied tests -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L

open Wick.Clock.ArrayCore Sweep.Beacon
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ u v : Fin (side n)}
  {Y₁ Y₂ : Finset X} {l m r d k' a Z₁ : ℕ} {b' θ : ℝ}
  {G : Spectral.Grid δ (side l)} {Z Z' : Finset (Label m X)}
  {M : ℕ} {ν H D₀ R : ℝ} {i : I}
local notation "t₁" => (Sweep.tick (Sweep.width X I))
local notation "V₀" => Fintype.card X
local notation "Y" => dilate t U
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜

variable [Fintype J]
local notation "𝓥" => (Finset.image e (sites F c))
local notation "𝓖" => incidentSites δ 𝓥
local notation "𝓢" => slab m k' d r 𝓖
local notation "𝓘" => slab m k' a₁.val (a₂.val + 2*V₀) Y₂

omit [Fintype B] in
theorem rim_nonempty (he : side n = side m*k') (hk : 0 < k') (hd : d ≤ r) (hr : r < side n)
    (hy : ∃ j, F j = c) : (𝓢).Nonempty := by
  obtain ⟨j,hj⟩ := hy
  have hj' : e j ∈ 𝓥 := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hx : e j ∈ 𝓖 :=
    mem_union_left _ (mem_image.mpr ⟨.inr (e j),mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩)
  let w : Fin (side n) := ⟨r,hr⟩
  exact ⟨_,in_slab he hk (z := t₁ w) (by rw [Sweep.tick,stage_clock]; exact hd)
    (by rw [Sweep.tick,stage_clock]) hx⟩

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m k' a Z₁ b')
include z

theorem Survey.buffered (hp : Prepared e δ F c S D T K L h t U β η)
    (hq : padding e δ F c Y₂ a) (hd : guardsTime D L a u v)
    (hu : u.val+k' ≤ a₁.val) (hv : a₂.val+2*V₀+k' ≤ v.val) :
    deep δ T r₁ c₁ L a (fence 𝓘 k') := by
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,hp.clean.read⟩
  have hh := z.band.covered (t := t) (U := U) (μ := μ) (β := β) g hp.clean.join
    (loss_count z.hg hp.loss (by linarith only [z.he])) hq hd
  rintro ⟨w,x⟩ hx
  exact hh _ (slab_inner z.he₁ z.hk hu hv hx)

theorem Survey.ready (hp : Prepared e δ F c S D T K L h t U β η)
    (hq : padding e δ F c Y₂ a) (hd : guardsTime D L a u v)
    (hu : u.val+k' ≤ a₁.val) (hv : a₂.val+2*V₀+k' ≤ v.val)
    (h₀ : d ≤ r) (hr : r < side n) (hc : ∃ j, F j = c)
    (hs : ∀ w : Fin (side n), Wire.zIndex n w ∈ S → d ≤ w.val ∧ w.val ≤ r)
    (hobs : ∀ x ∈ 𝓢, ¬Beacon.hidden G (shadow G t U μ β Y i m k' T) x)
    (ha : Station e F c S D T L α₁ a₁) (hb : Station e F c S D T L α₂ a₂)
    (hn : α₁ ≠ α₂) (hz : T z₀ = none)
    (h₁ : idleRows V₀ a₁ T) (h₂ : idleRows V₀ a₂ T) :
    Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a 𝓘 𝓢 T :=
  ⟨hp,z.buffered hp hq hd hu hv,z.rim hp hs,rim_nonempty z.he₁ z.hk h₀ hr hc,
    hobs,ha,hb,hn,hz,h₁,h₂⟩

end AH.Census.Group
