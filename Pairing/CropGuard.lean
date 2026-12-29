module

public import Pairing.CropTime

/-! # The bins adjacent to the first and last changes are sufficient -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "𝒜" => display e I F c S D T L

open Wick.Clock.ArrayCore
variable [Fintype B] {b₁ b₂ α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)}
  {i₁ i₂ : Deck e I F c S D T L} {l' : ℕ} {G : Spectral.Grid δ (side l')}
  {Y₁ Y₂ Y₃ : Finset X} {x y : X} {r : ℝ}
local notation "t₀" => (pinSlot X I)
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)
local notation "𝓜" => taggedAt e I F c S D T L
local notation "𝓖" => Guarded 𝒜 u₁ w₁

omit [Fintype B] in
theorem taggedAt.moves (ha : 𝓜 b₁ i₁) : ¬stays F c (D b₁) Φ := by
  obtain ⟨_,_,_,hs,_⟩ := ha
  exact hs.changes

theorem Ribbon.strict (r : Ribbon S D L) (b : B) : (D b).first < (D b).stop := by
  have := r.long b
  have := r.pos
  unfold Bin.stop
  omega

theorem taggedAt.guarded (r₀ : Ribbon S D L) (g : Scan e δ F c S D T K L h)
    (h₁ : 𝓜 b₁ i₁) (h₂ : 𝓜 b₂ i₂) (hr : Ride 𝒜 i₁ i₂)
    (ha : Station e F c S D T L α₁ a₁) (hb : Station e F c S D T L α₂ a₂)
    (he : (D α₁).stop = (D b₁).first) (he' : (D b₂).stop = (D α₂).first) :
    𝓖 i₁ i₂ := by
  have hL := r₀.locate ha.site
  have hR := r₀.locate hb.site
  have hl : u₁ < (𝒜 i₁).enters.1 := by
    obtain ⟨l,_,hl,_,hl',_⟩ := h₁.interval r₀
    rw [hl]; exact pins_strict X I (by omega)
  have hu : (𝒜 i₂).leaves.1 < w₁ := by
    obtain ⟨_,u,_,hu,_,hu'⟩ := h₂.interval r₀
    rw [hu]; exact pins_strict X I (by omega)
  have ht : (𝒜 i₁).enters.1 < (𝒜 i₂).leaves.1 := by
    rcases Ride.order hr g.progress with rfl|e
    · exact g.progress _
    exact (g.progress i₁).trans_le (e.trans (g.progress i₂).le)
  refine ⟨hr,⟨(ht.trans hu).le,hl.trans (g.progress _)⟩,
    ⟨((g.progress _).trans hu).le,hl.trans ht⟩,?_,?_⟩
  · intro z hz hd hn hc
    obtain ⟨b,hm⟩ := tagged_of_change hc
    have hb : b ≠ α₁ := fun e => hm.moves (e.symm ▸ ha.still)
    have he₁ := hm.earlier r₀ g h₁ hz hn
    obtain ⟨_,u,_,hu,_,hu'⟩ := hm.interval r₀
    have hl' := (pins_strict X I).lt_iff_lt.mp (hd.2.trans_eq hu)
    have := r₀.compare hb
    have := r₀.strict b
    omega
  intro z hz hd hn hc
  obtain ⟨b,hm⟩ := tagged_of_change hc
  have hb' : b ≠ α₂ := fun e => hm.moves (e.symm ▸ hb.still)
  have he₁ := h₂.earlier r₀ g hm hz hn.symm
  obtain ⟨l,_,hl,_,hl',_⟩ := hm.interval r₀
  have hu' := (pins_strict X I).le_iff_le.mp (hl.symm.le.trans hd.1)
  have := r₀.compare hb'
  have := r₀.strict b
  omega

end AH.Census.Group
