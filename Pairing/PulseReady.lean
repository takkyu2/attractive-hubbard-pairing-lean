module

public import Pairing.PulseWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short regular moving pieces for any accepted clock window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "W₀" => Jump e S T b j k h i z
local notation "φ" => projected e S T

variable {η : ℝ}
local notation "Y" => dilate t U
local notation "𝓖" => GapScales (dt (side n) * (β*U/2)) Y L h

theorem Jump.regular (f : W₀) (hs : b.indices ⊆ S) (hd : Simple δ)
    (hx : nextTo δ (e j) (e k)) (hf : frequent F c b φ L) (hj : F j = c)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hw : 𝓖)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2)
    (hu : 12/Y^99 ≤ 1) :
    Piece.regular (Y^51) (z.tile Λ) ∧ (z.tile Λ).volume ≤ 1 := by
  have hv := f.volume hs hd hx t U μ β
  obtain ⟨h₁,h₂⟩ := size_bounds ht hβ (dilate_spec ht hU) hw hl hη he hf hj f.window
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le h₁) (sq_nonneg _)
  rw [← hv] at h₁ h₂ hp
  obtain ⟨a,ha,hb⟩ := hx
  obtain ⟨l,r,l',r',hb',hw',_,_,rfl⟩ := f
  exact ⟨⟨cross_nn t U μ β T hd
      (show (fineSpan I (e j) hb' hw'.a.lt hw'.a.bound).site = _ from ha)
      (show (fineSpan I (e k) hb' hw'.d.lt hw'.d.bound).site = _ from hb) ht hβ,
      hp,Or.inl (h₂.trans hu),h₁⟩,h₂.trans hu⟩

theorem Jump.short (f : W₀) (hs : b.indices ⊆ S)
    (hf : frequent F c b φ L) (hj : F j = c) (hk : F k = c) :
    (foot I T z).card ≤ 4*L := by
  obtain ⟨l,r,l',r',hb,hw,_,_,rfl⟩ := f
  have h₁ := hw.a.area I hb hs hf hj
  have h₂ := hw.d.area I hb hs hf hk
  rw [move_foot]
  refine (card_union_le _ _).trans ?_
  rw [← track_le,← track_le]
  omega

theorem Jump.order (f : W₀) :
    max z.upper.lo.val z.lower.lo.val = (pinSlot X I (b.stage i)).val := by
  obtain ⟨l,r,l',r',hb,hw,rfl,_,rfl⟩ := f
  change max (pinSlot X I (b.stage l)).val (pinSlot X I (b.stage l')).val = _
  have h₁ := hw.a.lt.trans hw.a.bound
  have h₂ := hw.d.lt.trans hw.d.bound
  rcases le_total l l' with h|h
  · rw [max_eq_right h,max_eq_right]
    exact (pins_strict X I).monotone (le_of_not_gt fun hn => h.not_gt ((hb.lt h₂ h₁).mp hn))
  rw [max_eq_left h,max_eq_left]
  exact (pins_strict X I).monotone (le_of_not_gt fun hn => h.not_gt ((hb.lt h₁ h₂).mp hn))

theorem Jump.bin [Fintype B] {u v : B} (hd : Layout S D)
    (f : Jump e S T (D u) j k h i z) (g : Jump e S T (D v) j' k' h i' z) : u = v := by
  obtain ⟨a,ha,ha'⟩ := f.start
  obtain ⟨d,hd',hd''⟩ := g.start
  obtain rfl := (pins_strict X I).injective (ha.symm.trans hd')
  exact of_not_not fun he => disjoint_left.mp (hd.dis u v he) ha' hd''

theorem Jump.slot (f : W₀) (g : Jump e S T b j' k' h i' z) : i = i' := by
  have he := (pins_strict X I).injective (Fin.ext (f.order.symm.trans g.order))
  obtain ⟨_,_,_,_,hb,hw,rfl,_,_⟩ := f
  obtain ⟨_,_,_,_,_,hw',rfl,_,_⟩ := g
  have h₁ := hw.a.lt.trans hw.a.bound
  have h₂ := hw.d.lt.trans hw.d.bound
  have h₃ := hw'.a.lt.trans hw'.a.bound
  have h₆ := hw'.d.lt.trans hw'.d.bound
  have hv := congrArg Fin.val he
  rw [hb _ (max_lt h₁ h₂),hb _ (max_lt h₃ h₆)] at hv
  omega

end Pulse
end AH.Census.Group
