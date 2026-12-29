module

public import Pairing.GuardBin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Track separation using exactly the same-bin collision tests of the path measure -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "b₀" => (fun b => Bin.first (A b))
local notation "R₀" => Ribbon S A L

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "𝐸" => ({d b,d b + 1} : Finset ℕ)
local notation "𝐸₀" => ({Bin.first (A b),Bin.first (A b) + 1} : Finset ℕ)
local notation "𝐽" => site δ b₀ x w

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}
local notation "𝐏" => finePins I T₀
local notation "𝐐" => atPin 𝐏 (pinSlot X I u₀) x₀ q

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝐢" => Contained T₀ (A b) q₀
local notation "𝐣" => Contained T₀ (A b') q₁
local notation "𝔿" => Departure T₀ A δ x w b q₀
local notation "𝔼" => Departure T₀ A δ y v₁ b' q₁
local notation "𝔾" => Spread T₀ A δ x w V
local notation "𝔾₁" => Spread T₀ A δ y v₁ V'

local notation "𝔄" => clear δ b₀ x y w v₁
local notation "𝔻" => Spread T₀ A' δ y w' V'

def Remote (δ : I → X) (T : Record X (side n)) (q q' : Block X I n) :=
  ∀ s d, q.leg s → q'.leg d → unlinkable δ T s d

def Across (δ : I → X) (T : Record X (side n)) (V W : Finset (Block X I n)) :=
  ∀ q ∈ V, ∀ q' ∈ W, Remote δ T q q'

def Alone (δ : I → X) (T : Record X (side n)) (V : Finset (Block X I n)) :=
  ∀ q ∈ V, ∀ q' ∈ V, q ≠ q' → Remote δ T q q'

local notation "𝐃" => Remote δ T₀ q₀ q₁
local notation "𝐇" => Across δ T₀ V V'
local notation "𝐐₀" => Alone δ T₀ V

omit [Fintype X] [Fintype I] in
theorem flip_adjacent (ha : Photo.adjacent δ x y) : Photo.adjacent δ y x :=
  ha.imp Eq.symm Photo.reverse

theorem Remote.flip (h : 𝐃) : Remote δ T₀ q₁ q₀ := by
  intro s d hs hd
  exact (h d s hd hs).imp (fun he => he.symm) (mt flip_adjacent)

theorem Across.flip (h : 𝐇) : Across δ T₀ V' V :=
  fun _ hq _ hq' => (h _ hq' _ hq).flip

omit [Fintype B] in
theorem distinct_bins (h : 𝐢) (h' : 𝐣) (hd : Layout S A) (hn : b ≠ b') : 𝐃 := by
  intro s d hs hd'
  exact .inl (disjoint_left.mpr fun _ hu hu' =>
    disjoint_left.mp (hd.dis _ _ hn) (h _ hs _ hu) (h' _ hd' _ hu'))

theorem Departure.place (hh : 𝔿) (r : R₀) (hs : q₀.leg s₀) :
    ∃ k ∈ 𝐸₀, s₀.site = 𝐽 k := by
  have he : s₀ = q₀.upper ∨ s₀ = q₀.lower := by
    cases q₀ <;> simp only [Placed.leg,Placed.upper,Placed.lower,or_self] at hs ⊢ <;> exact hs
  rcases he with rfl|rfl
  · exact ⟨(A b).first+1,by simp,by rw [hh.post,site_step (rank_first r),as_bin]⟩
  exact ⟨(A b).first,by simp,by rw [hh.pre,← as_bin]; rfl⟩

theorem Departure.remote (h : 𝔿) (h' : 𝔼) (r : R₀) (hc : 𝔄) : 𝐃 := by
  by_cases he : b = b'
  · subst b'
    intro s d hs hd
    obtain ⟨k,hk,hx⟩ := h.place r hs
    obtain ⟨l,hl,hy⟩ := h'.place r hd
    have he := hc.2 b h.step h'.step k hk l hl
    right
    rw [hx,hy]
    exact not_or.mpr he
  exact distinct_bins h.inside h'.inside r.fill.1 he

theorem Spread.alone (h : 𝔾) (r : R₀) : 𝐐₀ := by
  intro q hq q' hq' hn
  obtain ⟨b,hb⟩ := h.covers _ hq
  obtain ⟨b',hb'⟩ := h.covers _ hq'
  refine distinct_bins hb.inside hb'.inside r.fill.1 fun he => hn ?_
  subst b'
  exact h.single _ hq _ hq' b hb.began hb'.began

theorem Spread.across (h : 𝔾) (h' : 𝔾₁) (r : R₀) (hc : 𝔄) : 𝐇 := by
  intro q hq q' hq'
  obtain ⟨_,hb⟩ := h.covers _ hq
  obtain ⟨_,hb'⟩ := h'.covers _ hq'
  exact hb.remote hb' r hc

theorem Spread.later (h : 𝔾) (h' : 𝔻) (r : R₀) (r' : R₂) (hd : Disjoint S S') : 𝐇 := by
  intro q hq q' hq' s d hs hd'
  obtain ⟨b,hb⟩ := h.covers _ hq
  obtain ⟨b',hb'⟩ := h'.covers _ hq'
  exact .inl (disjoint_left.mpr fun _ hu hu' =>
    disjoint_left.mp hd (r.fill.1.sub b (hb.inside _ hs _ hu))
      (r'.fill.1.sub b' (hb'.inside _ hd' _ hu')))

end Passage
end AH.Census.Group.Heat.Motion
