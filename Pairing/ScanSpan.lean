module

public import Pairing.SelectPins
public import Pairing.MenuScan

/-! # The diameter of any closed itinerary accepted by the two clocks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}
local notation "𝙄" => M.issued g m σ D H η

variable {z z' : X} {G₀ : Finset X} {it : Itinerary X} {Y₀ : X → Prop}
local notation "🥁" => (itinerary δ (first A) (first A'))
local notation "🥂" => (🥁 x y (Sigma.fst v))
local notation "🥃" => (reachSize σ D H)
local notation "🥄" => (ShownRow A A' δ T p 𝙄)
local notation "🥅" => (selectPins A A' δ T' 𝙄 G₀)
local notation "🥇" => (rawList A A' δ p 🥅 none T)
local notation "🥐" => (fun z => inBox g 🥃 (z-x))
local notation "🥑" => (fun z => inBox g (🥃+🥃) (z-z'))

def footprintAt (a : Itinerary X) (z : X) :=
  a.1 = z ∨ a.2.1 = z ∨ ∃ k, a.2.2.1 k = z ∨ a.2.2.2 k = z

structure MenuTimes (M : RouteMenu A A' X K K') (σ D : ℝ) : Prop where
  time : ∀ b, 0 ≤ M.u b
  time' : ∀ b, 0 ≤ M.u' b
  pos : 0 < ∑ b, M.u b
  pos' : 0 < ∑ b, M.u' b
  scale : 0 ≤ D*σ

theorem ShownRow.box_left (h : 🥄 x y none v) (hs : MenuTimes M σ D)
    (hz : footprintAt 🥂 z) : 🥐 z := by
  have hw := h.accept.2.1.1
  have hw' := h.accept.2.2.1.1
  have hx := still g hs.scale x
  have hm : inBox g (D*σ) (v.1.2.1-x) := by
    have he : v.1.1 = v.1.2.1 := h.step.mid
    rw [← he,← h.step.left]
    exact solo.last g hw
  have h₁ (k) := (solo_region g hw hs.time hs.pos hx (le_refl 🥃) k).1
  have h₂ (k) := (solo_region g hw' hs.time' hs.pos' hm (le_refl 🥃) k).1
  rcases hz with rfl | rfl | ⟨k,hk|hk⟩
  · have h₀ := h₁ 0
    simp only [site,before,not_lt_zero,filter_false,walked,sum_empty,add_zero] at h₀
    exact h₀
  · have hv := h₂ (univ.sup (first A')+1)
    rw [final_position _ h.step.right] at hv
    exact hv
  · exact hk ▸ h₁ k
  exact hk ▸ h₂ k

theorem selectPins.diameter (hc : sameClock T T') (hs : MenuTimes M σ D)
    (hi : it ∈ 🥇) (ha : footprintAt it z') (hb : footprintAt it z) : 🥑 z := by
  rw [selectPins,pinCheck.closure hc] at hi
  obtain ⟨x,y,v,hv,rfl⟩ := hi
  have h := hv.forget
  exact (h.box_left hs hb).join g ((h.box_left hs ha).flip g) le_rfl

end Passage
end AH.Census.Group.Heat.Motion
