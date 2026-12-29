module

public import Pairing.RideCounted
public import Pairing.StreamAssemble

/-! # A canonical assembly with no open ends on the union of the watched displays -/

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
local notation "𝒰" => (tableau_tiled (δ := δ) (S := S) (D := D) (T := T) (L := L))

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}
local notation "𝝮" => (movePool δ S D T L)
local notation "𝝲" => (Pulse.stock ℬ₁)

open Pulse
local notation "𝝴" => (Empty.elim : Empty → Strip X I (side n))
local notation "𝝵" => (Assembly T 𝝲 𝝮 𝝴 𝝴)

theorem movePool.assembly : 𝝵 := by
  constructor
  · exact fun _ hp => (movePool.mem.mp hp).2
  · rintro (⟨P',hP⟩|j)
    · exact tableau_valid (δ := δ) (S := S) (D := D) (L := L)
        ⟨P',(movePool.mem.mp hP).1⟩
    exact j.elim
  · rintro (⟨P',hP⟩|j) s' hs
    · exact mem_stock.mpr ⟨⟨P',(movePool.mem.mp hP).1⟩,hs⟩
    exact j.elim
  · intro s' hs
    obtain ⟨⟨P',hP⟩,hs'⟩ := mem_stock.mp hs
    change P'.leg s' at hs'
    cases P' with
    | quiet r p' =>
      change s' = r at hs'
      subst r
      exact .inl ⟨p',tableau_valid (δ := δ) (S := S) (D := D) (L := L) ⟨_,hP⟩⟩
    | move r d' =>
      exact .inr ⟨.inl ⟨_,movePool.mem.mpr ⟨hP,_,_,rfl⟩⟩,hs'⟩
  rintro (⟨P₁,h₁⟩|j) (⟨P₂,h₂⟩|k) s' hs' hd'
  · have hp : (⟨P₁,(movePool.mem.mp h₁).1⟩ : ℬ) = ⟨P₂,(movePool.mem.mp h₂).1⟩ :=
      (𝒰).unique_leg hs' hd'
    exact congrArg Sum.inl (Subtype.ext (congrArg (ℬ₁) hp))
  · exact k.elim
  · exact j.elim
  exact j.elim

theorem movePool.gradient {φ : Node X I (side n) → ℝ} (hφ : pinned I T φ)
    (hs : s ∈ 𝝲) : Pulse.gradient φ s = ∑ P ∈ 𝝮, Pulse.incidence s P := by
  simpa [balance] using (movePool.assembly.conservation hφ hs)

end AH.Census.Group
