module

public import Pairing.CropMarks

/-! # Comparing the bins of two visible changes of site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒜" => display e I F c S D T L

open Wick.Clock.ArrayCore
variable [Fintype B] {b₁ b₂ α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)}
  {i₁ i₂ : Deck e I F c S D T L} {l' : ℕ} {G : Spectral.Grid δ (side l')}
  {Y₁ Y₂ Y₃ : Finset X} {x y : X} {r : ℝ}
local notation "t₀" => (pinSlot X I)
local notation "𝓜" => taggedAt e I F c S D T L

theorem Ribbon.locate (r : Ribbon S D L) {v : Fin (side n)}
    (h : Wire.zIndex n v ∈ (D b₁).indices) :
    (D b₁).first ≤ v.val ∧ v.val < (D b₁).stop := by
  obtain ⟨l,hl,he⟩ := mem_image.mp h
  have he' : (D b₁).stage l = v := by rw [Bin.stage,he,Equiv.symm_apply_apply]
  exact he' ▸ r.where_in (mem_range.mp hl)

theorem Ribbon.compare (r : Ribbon S D L) (hne : b₁ ≠ b₂) :
    (D b₁).stop ≤ (D b₂).first ∨ (D b₂).stop ≤ (D b₁).first := by
  have hl b : 0 < (D b).len := (Nat.mul_pos (by decide : 0 < 2) r.pos).trans_le (r.long _)
  rcases lt_trichotomy ((D b₁).stage 0) ((D b₂).stage 0) with h|h|h
  · exact .inl (r.separate hne (hl _) (hl _) h)
  · have hh := r.where_in (hl b₁)
    rw [h] at hh
    have hh' := r.where_in (hl b₂)
    exact (disjoint_left.mp (r.fill.1.dis _ _ hne)
      (r.inside _ hh.1 hh.2) (r.inside _ hh'.1 hh'.2)).elim
  exact .inr (r.separate hne.symm (hl _) (hl _) h)

variable (r₀ : Ribbon S D L) (g : Scan e δ F c S D T K L h)
include r₀

theorem taggedAt.interval (ha : 𝓜 b₁ i₁) :
    ∃ l u : Fin (side n), (𝒜 i₁).enters.1 = t₀ l ∧ (𝒜 i₁).leaves.1 = t₀ u ∧
      (D b₁).first ≤ l.val ∧ u.val < (D b₁).stop := by
  obtain ⟨s,d,he,hs,hd⟩ := ha
  obtain ⟨l,hl,hl'⟩ := hd.started
  obtain ⟨u,hu,hu'⟩ := hs.ended
  rw [he]
  exact ⟨l,u,hl,hu,(r₀.locate hl').1,(r₀.locate hu').2⟩

include g in
theorem taggedAt.earlier (h₁ : 𝓜 b₁ i₁) (h₂ : 𝓜 b₂ i₂)
    (hr : Ride 𝒜 i₁ i₂) (hn : i₁ ≠ i₂) : (D b₁).stop ≤ (D b₂).first := by
  have he : b₁ ≠ b₂ := fun he => hn (h₁.unique g (he.symm ▸ h₂))
  apply (r₀.compare he).resolve_right
  intro h
  obtain ⟨l,u,hl,_,hl',_⟩ := h₁.interval r₀
  obtain ⟨v,w,_,hw,_,hw'⟩ := h₂.interval r₀
  have ht := (g.progress i₁).trans_le ((Ride.order hr g.progress).resolve_left hn)
  have hz := ht.trans (g.progress i₂)
  rw [hl,hw] at hz
  have := (pins_strict X I).lt_iff_lt.mp hz
  omega

end AH.Census.Group
