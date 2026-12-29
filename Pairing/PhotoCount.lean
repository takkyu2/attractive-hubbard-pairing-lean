module

public import Pairing.PhotoGate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measuring a static interval at one stage -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "ℛ₂" => finePins I T'
local notation "K₁" => Tiled ℛ M A
local notation "K₂" => Tiled ℛ₂ M' A'
local notation "𝓥" => Fin (side n)
local notation "h₄" => short T A L

variable [Fintype σ] [Fintype τ]

def ticks (T : Record X (side n)) : Block X I n → Finset 𝓥
  | .quiet a _ => track T a
  | .move _ _ => ∅

def observe (T : Record X (side n)) (A : σ → Block X I n)
    (x : X) (p : Bool) (u : 𝓥) (f : Finset 𝓥 → ℝ) :=
  ∑ i, if shows T (A i) x p u then f (ticks T (A i)) else 0

variable {f : Finset (Fin (side n)) → ℝ} {b : ℝ}

theorem seen.read (hs : seen T A x p u s) (h : K₁) (f : Finset 𝓥 → ℝ) :
    observe T A x p u f = f (track T s) := by
  obtain ⟨⟨i,hi⟩,hx,hu⟩ := hs
  have he : shows T (A i) x p u := ⟨s,hi,hx,hu⟩
  unfold observe
  rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left he,hi,ticks]
  exact fun j _ hj => ite_eq_right fun hj' => hj (single h hj' he)

omit [AddCommGroup X] in
theorem unread (hs : ¬ ∃ s, seen T A x p u s) (f : Finset 𝓥 → ℝ) :
    observe T A x p u f = 0 := by
  apply sum_eq_zero
  intro i _
  refine ite_eq_right ?_
  rintro ⟨a,ha,hx,hu⟩
  exact hs ⟨a,⟨i,ha⟩,hx,hu⟩

def agrees (T T' : Record X (side n)) (A : σ → Block X I n) (A' : τ → Block X I n)
    (x : X) (u : 𝓥) := ∀ p s, seen T A x p u s ↔ seen T' A' x p u s

theorem agrees.read (hs : agrees T T' A A' x u) (g : sameClock T T') (h : K₁) (h' : K₂)
    (p : Bool) (f : Finset 𝓥 → ℝ) : observe T A x p u f = observe T' A' x p u f := by
  by_cases he : ∃ s, seen T A x p u s
  · obtain ⟨a,ha⟩ := he
    rw [ha.read h,((hs p a).mp ha).read h',g.same_track a]
  rw [unread he,unread (show ¬ ∃ s, seen T' A' x p u s from
    fun ⟨a,ha⟩ => he ⟨a,(hs p a).mpr ha⟩)]

theorem limits (h : K₁) (hb : 0 ≤ b) (hf : ∀ s, seen T A x p u s →
    0 ≤ f (track T s) ∧ f (track T s) ≤ b) :
    0 ≤ observe T A x p u f ∧ observe T A x p u f ≤ b := by
  by_cases he : ∃ s, seen T A x p u s
  · obtain ⟨a,ha⟩ := he
    rw [ha.read h]
    exact hf a ha
  rw [unread he]
  exact ⟨le_rfl,hb⟩

def day (T : Record X (side n)) (A : σ → Block X I n) (x : X) (u : 𝓥) :=
  observe T A x true u fun _ => 1

def shared (T : Record X (side n)) (A : σ → Block X I n) (x y : X) (u : 𝓥) :=
  observe T A x false u fun a => observe T A y true u fun b => (a ∩ b).card

theorem day_le (h : K₁) (x : X) (u : 𝓥) : 0 ≤ day T A x u ∧ day T A x u ≤ 1 :=
  limits h zero_le_one fun _ _ => ⟨zero_le_one,le_rfl⟩

theorem shared_le (h : K₁) (l : h₄) (x y : X) (u : 𝓥) :
    0 ≤ shared T A x y u ∧ shared T A x y u ≤ 4*L := by
  refine limits h (by positivity) fun a ha => limits h (by positivity) fun b _ => ⟨?_,?_⟩
  · positivity
  exact_mod_cast (card_le_card (inter_subset_left : track T a ∩ track T b ⊆ track T a)).trans (ha.bound l)

theorem same_day (h : K₁) (h' : K₂) (g : sameClock T T') (hs : agrees T T' A A' x u) :
    day T A x u = day T' A' x u := hs.read g h h' _ _

theorem same_shared (h : K₁) (h' : K₂) (g : sameClock T T') (hx : agrees T T' A A' x u)
    (hy : agrees T T' A A' y u) : shared T A x y u = shared T' A' x y u := by
  unfold shared
  rw [hx.read g h h']
  exact congrArg _ (funext fun a => hy.read g h h' _ (fun b => ((a ∩ b).card : ℝ)))

end Photo
end AH.Census.Group
