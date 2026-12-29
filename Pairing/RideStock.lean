module

public import Pairing.RideIsolated

/-! # A short stock closed under all regular moves seen by the joint scan -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}
local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}
local notation "𝝮" => (movePool δ S D T L)
local notation "𝝲" => (Pulse.stock ℬ₁)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝼" => (lines δ t U μ β T)
local notation "𝝽" => (dilate t U)
local notation "𝝿" => (staticPool δ S D T L v S₀ E)
local notation "𝞁" => (Piece.regular (𝝽^51))

def guardStock (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (t U μ β : ℝ) :=
  (Pulse.stock (tableau δ S D T L)).filter fun s =>
    (track T s).card ≤ 2*L ∧ ∀ P ∈ movePool δ S D T L, P.leg s →
      Piece.regular ((dilate t U)^51) (P.tile (lines δ t U μ β T))

local notation "𝝾" => (guardStock δ S D T L t U μ β)
local notation "𝞀" => (Pulse.trim 𝝾 𝝿)

theorem watched.unique_leg (hp : watched δ S D T L P) (hq : watched δ S D T L Q)
    (hs : P.leg s) (hd : Q.leg s) : P = Q := by
  have hh : (⟨P,hp⟩ : ℬ) = ⟨Q,hq⟩ := tableau_tiled.unique_leg (s := s) hs hd
  exact congrArg Subtype.val hh

theorem guardStock.sub : 𝝾 ⊆ 𝝲 := fun _ ha => (mem_filter.mp ha).1

theorem guardStock.has (hp : watched δ S D T L P) (hs : P.leg s)
    (ht : (track T s).card ≤ 2*L) (hr : Pulse.moves P → 𝞁 (P.tile 𝝼)) : s ∈ 𝝾 := by
  refine mem_filter.mpr ⟨mem_stock.mpr ⟨⟨P,hp⟩,hs⟩,ht,?_⟩
  intro Q' hq ha
  obtain ⟨hq,hm⟩ := movePool.mem.mp hq
  rw [hp.unique_leg hq hs ha] at hr
  exact hr hm

theorem guardStock.moves_in (hp : P ∈ 𝝮) (hr : 𝞁 (P.tile 𝝼)) (hs : P.leg s) : s ∈ 𝝾 :=
  guardStock.has (movePool.mem.mp hp).1 hs (movePool.size hp hs) (fun _ => hr)

theorem staticPool.sub : 𝝿 ⊆ 𝝮 := by
  intro P' hp
  obtain ⟨hw,hm,_⟩ := staticPool.mem.mp hp
  exact movePool.mem.mpr ⟨hw,hm⟩

theorem guardStock.keep : retained 𝝾 𝝿 := by
  intro P' hp s' hs hl d' hd
  have hn := staticPool.sub hp
  exact moves_in hn ((mem_filter.mp hs).2.2 _ hn hl) hd

theorem guardStock.rates : ratesIn δ T t U μ β 𝞀 := by
  intro P' hp
  obtain ⟨hp,d',hd,hl⟩ := trim_mem.mp hp
  exact (mem_filter.mp hd).2.2 _ (staticPool.sub hp) hl

end AH.Census.Group
