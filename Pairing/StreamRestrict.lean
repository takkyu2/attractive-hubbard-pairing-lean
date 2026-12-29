module

public import Pairing.StreamTrim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Auxiliary links outside a local region have zero incidence on its intervals -/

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
local notation "d₀" => Fintype.card I
local notation "Δ" => dt (side n)

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}
local notation "A₀" => C₀.links ℓ Z
local notation "D₁" => D₀.links ℓ Z

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

variable {E₀ : Ends (Node X I (side n))} {u₀ v₀ : Ends.idx E₀ → Strip X I (side n)}
local notation "Δ₁" => trim G V

theorem shows.iff (h : shows I T₀ s w₀) (hg : ∀ d ∈ G, uncolored I T₀ d) :
    w₀ ∈ covered G ↔ s ∈ G := by
  constructor
  · rintro ⟨d,hd,he⟩
    rw [holdsAt.same h.1 (hg _ hd) h.2 he]
    exact hd
  intro hs
  exact ⟨s,hs,h.2⟩

theorem shows.edge (h : shows I T₀ s w₀) (hs : s ∈ G) : Pulse.edge G w₀ := by
  obtain ⟨hx,hl,hr⟩ := holds_iff.mp h.2
  exact ⟨s,hs,hx,hl.le,hr⟩

theorem restrict_balance
    (h₁ : ∀ i, shows I T₀ (u₀ i) (E₀.row i))
    (h₂ : ∀ i, shows I T₀ (v₀ i) (E₀.col i))
    (ho : ∀ i, edge G (E₀.row i) → E₀.col i ∈ covered G)
    (hs : s ∈ G) :
    balance Δ₁ (fun i : Included E₀ G => u₀ i.val) (fun i => v₀ i.val) s =
    balance V u₀ v₀ s := by
  rw [balance,balance,trim_total hs]
  apply congrArg (_ + ·)
  rw [sum_over (fun i => E₀.col i ∈ covered G) (fun i => unit s (u₀ i) - unit s (v₀ i))]
  apply sum_congr rfl
  intro i _
  by_cases hi : E₀.col i ∈ covered G
  · exact ite_eq_left hi
  have hu : s ≠ u₀ i := by
    rintro rfl
    exact hi (ho _ ((h₁ i).edge hs))
  have hv : s ≠ v₀ i := by
    rintro rfl
    exact hi ⟨_,hs,(h₂ i).2⟩
  simp [hi,unit,hu,hv]

variable [Fintype ι]

theorem Sockets.ends (g : Sockets I T₀ C₀ D₀) (i : (D₁).idx) :
    shows I T₀ ((A₀).row i) ((D₁).row i) ∧ shows I T₀ ((A₀).col i) ((D₁).col i) := by
  change shows I T₀ (C₀.up ℓ Z i.val) (D₀.up ℓ Z i.val) ∧
    shows I T₀ (C₀.down ℓ Z i.val) (D₀.down ℓ Z i.val)
  by_cases h : i.val ∈ Z
  · simp only [Socket.up,Socket.down,ite_eq_left h]
    exact ⟨g.gain _,g.loss _⟩
  simp only [Socket.up,Socket.down,ite_eq_right h]
  exact ⟨g.late _,g.early _⟩

end Pulse
end AH.Census.Group
