module

public import Pairing.PulseLedger
public import Pairing.PhotoWake
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding an ordinary line from a forced move and isolating all charges -/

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
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓛" => live V a f
local notation "𝓐" => array T G V a f
local notation "𝓙" => forced (κ := κ) T G V

variable {a' f' : κ' → Strip X I (side n)}

theorem unlinked (he : ¬ Photo.adjacent δ s.site d.site) :
    (Λ).submatrix s.pos d.pos = 0 := by
  ext i j
  change Λ (s.pos i) (d.pos j) = 0
  by_contra hn
  obtain ⟨l,_,hx,hv,_⟩ := entry_exact hn
  have hy : d.site = Sweep.head δ l := congrArg Prod.snd hv
  apply he
  cases l with
  | inl l => exact .inr ⟨l,hx,hy⟩
  | inr x => exact .inl (Eq.trans (b := x) hx hy.symm)

def unlinkable (δ : I → X) (T : Record X (side n)) (s d : Strip X I (side n)) :=
  Disjoint (track T s) (track T d) ∨ ¬ Photo.adjacent δ s.site d.site

theorem unlinkable.empty (hs : s.BoundedBy ℛ false true) (hd : d.BoundedBy ℛ true false)
    (he : unlinkable δ T s d) :
    (Λ).submatrix s.pos d.pos = 0 :=
  he.elim (no_link hs hd) unlinked

theorem openings {w v : κ → Node X I (side n)}
    (g : Assembly T G V a f)
    (hs : ∀ i, ∃ k, (a i).pos k = w i)
    (hd : ∀ i, ∃ k, (f i).pos k = v i)
    (he : ∀ i, unlinkable δ T (a i) (f i)) :
    Vacancies 𝓐 Λ 𝓙 w v := by
  apply Assembly.gaps hs hd
  intro i
  have H : Placed.valid ℛ (.move (a i) (f i)) := g.valid (.inr i)
  exact (he i).empty H.1 H.2.1

theorem isolation
    (he : ∀ i j, i ≠ j → ∀ s d s' d',
      𝓛 i = .move s d → 𝓛 j = .move s' d' → unlinkable δ T s d') :
    isolated δ T 𝓐 := by
  rintro (i|i) (j|j) s d s' d' hi hj <;> simp only [array] at hi hj <;> try contradiction
  intro u l hs hd
  obtain ⟨hu,hx⟩ := mem_foot_quiet.mp hs
  obtain ⟨hv,hy⟩ := mem_foot_quiet.mp hd
  apply congrArg Sum.inr
  by_contra hn
  rcases he _ _ hn _ _ _ _ hi hj with h|h
  · exact disjoint_left.mp h hu hv
  exact h (.inr ⟨l,hx,hy⟩)

end Pulse
end AH.Census.Group
