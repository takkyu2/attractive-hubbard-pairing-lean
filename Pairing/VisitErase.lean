module

public import Pairing.VisitBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting background changes by subtracting the supported original assignment -/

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
local notation "α₁" => scanDial j S T t β h
local notation "Ω" => timing α₁ A δ x w

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "b₀" => (fun b => Bin.first (A b))

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}
local notation "𝓞" => overlay F₀ layer Z₀

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}
local notation "𝐷" => Quiet j F c₀ T₀ A F₀ layer Z₀ H₀
local notation "𝐷₂" => Photo.Setting δ F S A K L h R t U β ν η E D₀
local notation "𝐷₃" => Prepared j δ F c₀ S A T₀ K' L h t U β η

variable {Ω₀ : Type} {π : X → Ω₀} {ρ : Ω₀ → Ω₀ → ℕ} {o₀ : Ω₀}
  {r₀ r₁ r₂ r₃ K₀ : ℕ} {home : ι → Ω₀}
local notation "𝒁" => (univ.filter fun i => ρ o₀ (home i) ≤ r₀+r₁)

variable [Fintype ι] [Fintype J]
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {M M' : GibbsTrace.SqR (Node X I (side n))}
local notation "𝒃" => Viewing j δ T₀ F₀ S A π ρ home r₁ N K L R t U β ν η E x w

local notation "𝖹" => (moving F c₀ A (projected j S T₀))
local notation "𝖺" => (Pulse.pinned I T₀ 𝓞)

omit [Nonempty J] [Fintype ι] [Fintype J] [Fintype B] in
theorem stays_same_at (hb : (A b).indices ⊆ S)
    (hp : stays F c₀ (A b) (projected j S T₀)) (hφ : Pulse.pinned I T₀ φ)
    (hc : F c' = c₀) : SameAt T₀ (A b) φ (j c') := by
  obtain ⟨u,hu⟩ := hp
  intro i q hi hq l p hl hp
  rw [← hφ _ _ _ ((fine_some I _).mpr ⟨_,rfl,hq⟩),
    ← hφ _ _ _ ((fine_some I _).mpr ⟨_,rfl,hp⟩),
    hu c' hc i q ((projected_mark hb hi).mpr hq),hu c' hc l p ((projected_mark hb hl).mpr hp)]

omit [Nonempty J] [Fintype J] [Fintype B] [Fintype ι] in
theorem Quiet.erase (hq : Quiet j F c₀ T₀ A 𝓞 layer Z₀ H₀) : (∀ b, b ∉ H₀ → ∀ k, F k = c₀ → SameAt T₀ (A b) F₀ (j k)) := by
  intro b hb k hk i q hi hq' l p hl hp
  obtain ⟨hh,hu⟩ := hq b hb k hk
  have ht := hh i q hi hq' l p hl hp
  rw [overlay,overlay,sum_congr rfl (fun a ha => hu a ha i q hi hq' l p hl hp)] at ht
  exact add_right_cancel ht

omit [Nonempty J] in
theorem view_after_erase (hm : Veil.Measure ρ) (ha : 𝐷₂) (hb : 𝐷₃)
    (hw : (∀ i ∈ Z₀, Watch T₀ A (layer i) δ (α i) (words i))) (hs : (∀ i ∈ Z₀, ∀ k, ρ (home i) (π (site δ b₀ (α i) (words i) k)) ≤ r₁)) (hn : (∀ i ∈ Z₀, jumps univ (words i) ≤ N))
    (hp : (∀ k, F k = c₀ → ρ o₀ (π (j k)) ≤ r₀)) (hφ : 𝖺) (hh : (𝒁).card ≤ r₂)
    (hk : K'+r₂*N+r₂*N ≤ K)
    (hx : ∀ k, Field.Interior j δ F c₀ (site δ (first A) x w k)) : 𝒃 := by
  have hg : ∀ b, b ∉ 𝖹 → ∀ k, F k = c₀ → SameAt T₀ (A b) 𝓞 (j k) := by
    intro b he k h
    exact stays_same_at (ha.band.fill.1.sub b) (of_not_not (fun hg =>
      he (mem_filter.mpr ⟨mem_univ _,hg⟩))) hφ h
  have hc : (𝖹).card ≤ K' := hb.clean.read.count
  obtain ⟨H₁,h₁,h₂⟩ := few_noisy hm ha.band hw hs hn hp hg hh (Nat.add_le_add_right hc _)
  refine ⟨_,F,c₀,o₀,h,r₀,K',D₀,H₁,ha,hb,hx,hp,h₁.erase,?_⟩
  exact (Nat.add_le_add h₂ (Nat.mul_le_mul_right N hh)).trans hk

end Passage
end AH.Census.Group.Heat.Motion
