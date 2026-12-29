module

public import Pairing.GuardPack
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditions on single routes sufficient for all partial assemblies -/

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

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}

structure SideTest (δ : I → X) (T : Record X (side n)) (S : Finset (Coord n))
    (A : B → Bin n) (τ : Traffic B X) (G : Finset (Strip X I (side n)))
    (L : ℕ) (t U β η : ℝ) (a : Dial n X J) (x : X) (z : Word B I) : Prop where
  clock : a = scanDial a.e S T t β a.h
  can : τ.allowed δ (first A) x z
  contains : ∀ k, encloses G S (site δ (first A) x z k)
  scales : GapScales (dt (side n)*(β*U/2)) (dilate t U) L a.h
  reads : ∃ (Ω : Type) (F : J → Ω) (c : Ω) (K : ℕ),
    Prepared a.e δ F c S A T K L a.h t U β η ∧ strand a.e F c A δ x z

local notation "𝐙" => SideTest δ T S₁ A τ stock₀ L t U β η a x z

omit [Nonempty J] in
theorem SideTest.has (h : 𝐙) (ha : Ribbon S₁ A L) : housed a A δ T S₁ t β x z := by
  obtain ⟨_,_,_,_,_,hw⟩ := h.reads
  rw [h.clock]
  exact house hw ha (fun _ _ => Iff.rfl)

structure ChecksOn (M : Table δ A A' ι Y J J') (T : Record X (side n))
    (S₁ S₂ : Finset (Coord n)) (L : ℕ) (τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I))
    (τ : Traffic B X) (τ' : Traffic C X) (G : Finset (Strip X I (side n)))
    (base : Finset (Block X I n)) (ports : Socket ι Y (Strip X I (side n)))
    (φ : Node X I (side n) → ℝ) (t U μ β η : ℝ) : Prop where
  geom : Strips T A A' S₁ S₂ L τ₀ τ₁ τ₂ M.x M.y M.mid ports
  env : Surroundings δ T A A' τ τ' φ base
  fix : Fixed δ T t U μ β G base ports L
  initial : InitialLaw G base ports φ
  apart : ∀ z, ¬Photo.adjacent δ (M.mid (!z)) (M.mid z)
  near : M.tolls.short
  simple : Simple δ
  hop : 0 < t
  attr : 0 < U
  temp : 0 < β
  fine : 0 < η
  small : η ≤ 1/2
  large : 12/(dilate t U)^99 ≤ 1
  early : ∀ i l v, M.weight i l v ≠ 0 →
    SideTest δ T S₁ A τ G L t U β η (M.a i l) (M.x i) v.1.2.2.1
  late : ∀ i l v, M.weight i l v ≠ 0 →
    SideTest δ T S₂ A' τ' G L t U β η (M.a' i l) v.1.2.1 v.1.2.2.2

local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

theorem ChecksOn.exists_recorder (h : 𝐏) : Nonempty (Recorder M T S₁ S₂ t β) :=
  M.recorder fun i l v hv =>
    ⟨(h.early i l v hv).has h.geom.front,(h.late i l v hv).has h.geom.rear⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
