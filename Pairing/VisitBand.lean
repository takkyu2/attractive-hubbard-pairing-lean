module

public import Pairing.VisitQuiet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One static charge from local background changes and a group covering the route -/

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

local notation "𝓒" => copy a A δ T' S t β x w z V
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
local notation "𝚻" => paint I T₀ 𝓞
local notation "𝖲" => Samples T₀ A F₀ field

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}
local notation "𝓞₁" => overlay F₀ layer (insert o Z₀)
local notation "𝚻₁" => paint I T₀ 𝓞₁
local notation "𝓒₂" => Clear I T₀ F₀ layer (insert o Z₀)

variable {K' R : ℕ} {E D₀ ν : ℝ}
local notation "𝓿" => (fun i => trail δ b₀ (α i) (words i))

variable {Ω₀ : Type} {π : X → Ω₀} {ρ : Ω₀ → Ω₀ → ℕ} {o₀ : Ω₀}
  {r₀ r₁ r₂ r₃ K₀ : ℕ} {home : ι → Ω₀}

variable [Fintype ι] [Fintype J]
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {M M' : GibbsTrace.SqR (Node X I (side n))}
local notation "𝖬" => Photo.Matched δ 𝚻 𝚻₁ M M' blocks blocks' L
local notation "𝖥" => Photo.film δ 𝚻 𝚻₁ blocks blocks'
local notation "𝖼" => chem (Fintype.card I) t U ν
local notation "𝖾" => binError (Fintype.card I) R K E η
local notation "𝖻" => Field.cost δ ν u field 𝓿 o Z₀

def Viewing (j : J ↪ X) (δ : I → X) (T : Record X (side n)) (φ : Node X I (side n) → ℝ)
    (S : Finset (Coord n)) (A : B → Bin n) (π : X → Ω₀) (ρ : Ω₀ → Ω₀ → ℕ) (home : ι → Ω₀)
    (r₁ N K L R : ℕ) (t U β ν η E : ℝ) (x : X) (w : Word B I) :=
  ∃ (G : Type) (F : J → G) (c : G) (o : Ω₀) (h r K' : ℕ) (D : ℝ) (H : Finset B),
    Photo.Setting δ F S A K L h R t U β ν η E D ∧
    Prepared j δ F c S A T K' L h t U β η ∧
    (∀ k, Field.Interior j δ F c (site δ (first A) x w k)) ∧
    (∀ k, F k = c → ρ o (π (j k)) ≤ r) ∧
    (∀ b, b ∉ H → ∀ k, F k = c → SameAt T (A b) φ (j k)) ∧
    H.card + (univ.filter fun i => ρ o (home i) ≤ r+r₁).card*N ≤ K

local notation "𝒃" => Viewing j δ T₀ F₀ S A π ρ home r₁ N K L R t U β ν η E x w
local notation "𝒄" => Viewing j δ T₀ F₀ S A π ρ home r₁ N K L R t U β ν η E (α o) (words o)

omit [Nonempty J]

theorem Viewing.cover (a₀ : 𝒃) : ∃ P₀ : Finset X, P₀.card ≤ R ∧
    ∀ k y, Photo.adjacent δ (site δ (first A) x w k) y → y ∈ P₀ := by
  obtain ⟨_,F,c,_,_,_,_,_,_,ha,_,hx,_⟩ := a₀
  refine ⟨(univ.filter fun k => F k = c).image j,card_image_le.trans (ha.hw c),?_⟩
  intro k y hy
  obtain ⟨l,hl,he⟩ := hy.present (hx k)
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,he⟩

set_option maxHeartbeats 850000 in
theorem Viewing.price (a₀ : 𝒄) (hm : Veil.Measure ρ)
    (hc : 𝓒₂) (hw : (∀ i ∈ insert o Z₀, Watch T₀ A (layer i) δ (α i) (words i))) (hs : (∀ i ∈ insert o Z₀, ∀ k, ρ (home i) (π (site δ b₀ (α i) (words i) k)) ≤ r₁)) (hn : (∀ i ∈ insert o Z₀, jumps univ (words i) ≤ N))
    (hg : 𝖲) (hmat : 𝖬) (hi : o ∉ Z₀) (hr : (∀ b, u b = duration (A b).indices (β*scale t U))) :
    Photo.Estimate δ 𝚻 𝚻₁ L 𝖥 S t U 𝖼 β 𝖻 (2*𝖾) := by
  obtain ⟨_,F,c,_,_,_,_,_,_,ha,hp,hx,hy,hf,hk⟩ := a₀
  obtain ⟨_,hu,hl⟩ := few_noisy hm ha.band hw hs hn hy hf le_rfl hk
  exact panel ha hp hu hl hc hw hg hmat hi hx hr

end Passage
end AH.Census.Group.Heat.Motion
