module

public import Pairing.StreamAssemble
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Any existing physical tiling realizes its intrinsic ordinary and end-link lists -/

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
local notation "ℛ" => finePins I T
local notation "d₀" => Fintype.card I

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
local notation "𝓛" => live V a f

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

def represents (A : σ → Block X I n) (r : κ → σ) (V : Finset (Block X I n))
    (j : σ) : ↥V ⊕ κ → Prop
  | .inl z => j ∉ Set.range r ∧ A j = z.val
  | .inr i => j = r i

omit [AddCommGroup X] [Fintype σ] in
theorem represents.unique {i k : ↥V ⊕ κ} {j : σ} (hr : Function.Injective r)
    (h : represents A r V j i) (h' : represents A r V j k) : i = k := by
  rcases i with i|i <;> rcases k with k|k <;> simp only [represents] at h h'
  · exact congrArg Sum.inl (Subtype.ext (h.2.symm.trans h'.2))
  · exact (h.1 ⟨_,h'.symm⟩).elim
  · exact (h'.1 ⟨_,h.symm⟩).elim
  exact congrArg Sum.inr (hr (h.symm.trans h'))

variable (hv : ordinary A r = V) (hf : ∀ i, A (r i) = .move (a i) (f i))
include hv hf

omit [AddCommGroup X] in
theorem represent (i : ↥V ⊕ κ) : ∃ j, A j = 𝓛 i ∧ represents A r V j i := by
  rcases i with ⟨z,hz⟩|i
  · rw [← hv] at hz
    obtain ⟨_,j,hj,he⟩ := belongs.mp hz
    exact ⟨j,he,hj,he⟩
  exact ⟨r i,hf i,rfl⟩

theorem from_tiling (h : Tiled ℛ M A) (hr : Function.Injective r) :
    Assembly T (stock A) V a f := by
  constructor
  · intro z hz
    rw [← hv] at hz
    exact (belongs.mp hz).1
  · intro i
    obtain ⟨j,hj,_⟩ := represent hv hf i
    rw [← hj]
    exact h.valid j
  · intro i s hs
    obtain ⟨j,hj,_⟩ := represent hv hf i
    exact mem_stock.mpr ⟨j,hj.symm ▸ hs⟩
  · intro s hs
    obtain ⟨j,hj⟩ := mem_stock.mp hs
    have h₀ := h.valid j
    by_cases hr' : j ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hr'
      rw [hf] at hj
      exact .inr ⟨.inr i,hj⟩
    cases he : A j with
    | quiet x p =>
      rw [he] at hj h₀
      change s = x at hj
      exact .inl ⟨p,hj.symm ▸ h₀⟩
    | move x y =>
      have hh : A j ∈ V := by
        rw [← hv]
        exact belongs.mpr ⟨⟨x,y,he⟩,j,hr',rfl⟩
      exact .inr ⟨.inl ⟨A j,hh⟩,hj⟩
  intro i k s hi hk
  obtain ⟨j,hj,hj'⟩ := represent hv hf i
  obtain ⟨l,hl,hl'⟩ := represent hv hf k
  rw [← hj] at hi
  rw [← hl] at hk
  obtain rfl := h.unique_leg hi hk
  exact hj'.unique hr hl'

end Pulse
end AH.Census.Group
