module

public import Pairing.PatchSigns

/-! # The common interval of strips seen by every successful scan of a site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}
local notation "🅖" => (guardStock δ S A T L t U μ β)

variable {u₀ : Stamp (side n) (Sweep.width X I)}

def windowStrip (T : Record X (side n)) (τ₀ τ₂ : Stamp (side n) (Sweep.width X I))
    (s : Strip X I (side n)) :=
  uncolored I T s ∧ ∃ u, τ₀ < u ∧ u ≤ τ₂ ∧ holdsAt s (u,s.site)

local notation "🅛" => (windowStrip T τ₀ τ₂)

theorem windowStrip.copy (hs : 🅛 s) (hc : sameClock T T') :
    windowStrip T' τ₀ τ₂ s := ⟨hs.1.copy hc,hs.2⟩

theorem windowStrip.stored (hs : 🅛 s)
    (hh : ∀ u, τ₀ < u → u ≤ τ₂ → (u,s.site) ∈ covered 🅖) : s ∈ 🅖 := by
  obtain ⟨hu,u,hl,hr,h⟩ := hs
  obtain ⟨d,hd,h'⟩ := hh u hl hr
  rw [holdsAt.same hu (guardStock.gaps hd) h h']
  exact hd

theorem windowStrip.between (hs : 🅛 s) (ha : holdsAt s (u₀,s.site))
    (hl : ¬ holdsAt s (τ₀,s.site)) (hr : ¬ holdsAt s (τ₂,s.site)) :
    τ₀ < u₀ ∧ u₀ ≤ τ₂ := by
  obtain ⟨_,u,h₁,h₂,hu⟩ := hs
  obtain ⟨_,h₃,h₄⟩ := holds_iff.mp hu
  obtain ⟨_,h₅,h₆⟩ := holds_iff.mp ha
  exact ⟨lt_of_not_ge (fun h => hl (holds_iff.mpr ⟨rfl,h₅.trans_le h,h₁.le.trans h₄⟩)),
    le_of_not_gt (fun h => hr (holds_iff.mpr ⟨rfl,h₃.trans_le h₂,h.le.trans h₆⟩))⟩

end AH.Census.Group.Heat.Motion.Passage
