module

public import Pairing.PulseArray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary moves, charges and marked gaps after assembly -/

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

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓐" => array T G V a f
local notation "𝓙" => forced (κ := κ) T G V

namespace Assembly

theorem regular {r₀ : ℝ} (h : ∀ z ∈ V, Piece.regular r₀ (z.tile M)) :
    ∀ i ∉ Set.range 𝓙, Piece.regular r₀ (pieces M 𝓐 i) := by
  rintro (x|i|i) hn
  · trivial
  · exact h _ i.property
  exact (hn ⟨i,rfl⟩).elim

variable (g : Assembly T G V a f)
theorem gaps {w v : κ → Node X I (side n)}
    (hs : ∀ i, ∃ k, (a i).pos k = w i)
    (hd : ∀ i, ∃ k, (f i).pos k = v i)
    (he : ∀ i, (Λ).submatrix (a i).pos (f i).pos = 0) :
    Vacancies 𝓐 Λ 𝓙 w v :=
  ⟨forced_inj,fun i => ⟨a i,f i,rfl,hs i,hd i,he i⟩⟩

include g
variable [Fintype κ]

theorem recover : ordinary 𝓐 𝓙 = V := by
  ext z
  rw [belongs]
  constructor
  · rintro ⟨hm,(i|i|i),hi,rfl⟩
    · simp [array,moves] at hm
    · exact i.property
    exact (hi ⟨i,rfl⟩).elim
  intro hz
  refine ⟨g.moving _ hz,.inr (.inl ⟨z,hz⟩),?_,rfl⟩
  rintro ⟨i,he⟩
  simp [forced] at he

theorem count :
    (univ.filter fun i => (pieces M 𝓐 i).charged).card = V.card + Fintype.card κ := by
  have hk (i : ↥V) : (pieces M 𝓐 (.inr (.inl i))).charged = true := by
    obtain ⟨x,y,hi⟩ := g.moving _ i.property
    simp [pieces,array,live,hi,Placed.tile,Piece.charged]
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [hk,ite_true,sum_const,smul_eq_mul,card_univ,Fintype.card_coe,mul_one]
  simp [pieces,array,live,Placed.tile,Piece.charged]

end Assembly

end Pulse
end AH.Census.Group
