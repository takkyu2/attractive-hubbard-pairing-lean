module

public import Pairing.Fog

/-! # Every unavailable cut pair has a short-window failure or a shadow witness -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}

open Wick.Clock.ArrayCore Sweep.Beacon
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ u v : Fin (side n)}
  {Y₁ Y₂ : Finset X} {l m r d k' a Z₁ : ℕ} {b' θ : ℝ}
  {G : Spectral.Grid δ (side l)} {Z Z' : Finset (Label m X)}
  {M : ℕ} {ν H D₀ R : ℝ} {i : I}
local notation "V₀" => Fintype.card X
local notation "Y" => dilate t U

variable [Fintype J]
local notation "𝓥" => (Finset.image e (sites F c))
local notation "𝓖" => incidentSites δ 𝓥
local notation "𝓢" => slab m k' d r 𝓖
local notation "𝓘" => slab m k' a₁.val (a₂.val + 2*V₀) Y₂

variable {V : Finset (Fin (side n))} {P : Finset (Coord n)}

def unavailable (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (P : Finset (Coord n)) (V : Finset (Fin (side n)))
    (T : Record X (side n)) (K L h : ℕ) (t U μ β η : ℝ)
    (i : I) (G : Spectral.Grid δ (side l)) (k' : ℕ) (Z' : Finset (Label m X)) (ρ : ℕ) :=
  (ρ = 1 ∧ ¬Equipped e δ F c S D P V T K L h t U β η) ∨
  fog G (shadow G t U μ β (dilate t U) i m k' T) Z' ρ

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m k' a Z₁ b')
include z

theorem Survey.unavailable
    (hq : padding e δ F c Y₂ a) (hd : guardsTime D L a u v)
    (hu : u.val+k' ≤ a₁.val) (hv : a₂.val+2*V₀+k' ≤ v.val)
    (h₀ : d ≤ r) (hr : r < side n) (hc : ∃ j, F j = c)
    (hs : ∀ w : Fin (side n), Wire.zIndex n w ∈ S → d ≤ w.val ∧ w.val ≤ r)
    (ha : central (D α₁) L a₁) (hb : central (D α₂) L a₂)
    (hp : (D α₁).indices ⊆ P) (hp' : (D α₂).indices ⊆ P)
    (hn : α₁ ≠ α₂) (hz : z₀ ∈ V)
    (h₁ : faceRows V₀ a₁ ⊆ V) (h₂ : faceRows V₀ a₂ ⊆ V)
    (hu' : ¬Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a 𝓘 𝓢 T) :
    ∃ ρ, 0 < ρ ∧ Group.unavailable e δ F c S D P V T K L h t U μ β η i G k' 𝓢 ρ := by
  by_cases he : Equipped e δ F c S D P V T K L h t U β η
  · have hm : ∃ x ∈ 𝓢, Beacon.hidden G (shadow G t U μ β Y i m k' T) x := by
      by_contra! hobs
      have hj (b : Fin (side n)) : b ∈ faceRows V₀ b :=
        mem_filter.mpr ⟨mem_univ _,le_rfl,Nat.le_add_right ..⟩
      exact hu' (z.ready he.seen hq hd hu hv h₀ hr hc hs hobs
        (he.station ha hp (z.band.fill.1.sub _) (h₁ (hj _)))
        (he.station hb hp' (z.band.fill.1.sub _) (h₂ (hj _))) hn (he.free _ hz)
        (he.idle _ h₁) (he.idle _ h₂))
    obtain ⟨ρ,hρ,hf⟩ := fog_iff.mp hm
    exact ⟨ρ,hρ,.inr hf⟩
  exact ⟨1,by decide,.inl ⟨rfl,he⟩⟩

end AH.Census.Group
