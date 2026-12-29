module

public import Pairing.RideCrop
public import Pairing.GuardPack

/-! # Locality preserves both the observed intervals and the fixed exterior tests -/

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

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝾" => (guardStock δ S D T L t U μ β)
local notation "𝝿" => (staticPool δ S D T L v S₀ E)
local notation "𝞀" => (Pulse.trim 𝝾 𝝿)

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}

variable {j₁ : κ}

variable {z₇ : κ → X}

variable {Y₅ : X → Prop} {Y₁ : Finset (Strip X I (side n))}
local notation "𝞷" => (closeStock δ S D T L t U μ β Y₅)
local notation "𝞹" => (Fixed δ T t U μ β 𝞷 𝝿)
local notation "𝞺" => (Fixed δ T t U μ β 𝝾 𝝿)

theorem closeStock.cover (hs : σ₀ ∈ Pulse.covered 𝝾) (hy : Y₅ σ₀.2) :
    σ₀ ∈ Pulse.covered 𝞷 := by
  obtain ⟨s',hh,i',rfl⟩ := hs
  exact ⟨_,closeStock.mem hh hy,i',rfl⟩

theorem closeStock.through (hs : Pulse.through 𝝾 σ₀) (hy : Y₅ σ₀.2) :
    Pulse.through 𝞷 σ₀ := by
  obtain ⟨h₁,p',h₂,he,hp⟩ := hs
  exact ⟨closeStock.cover h₁ hy,p',closeStock.cover h₂ (he.symm ▸ hy),he,hp⟩

theorem closeStock.houses (hs : encloses 𝝾 S₀ x) (hy : Y₅ x) :
    encloses 𝞷 S₀ x :=
  fun u hu => closeStock.cover (hs u hu) hy

omit [Fintype κ] [Fintype Ω] in
theorem closeStock.fixed (a₀ : 𝞺 C₀ L) (hp : AllPorts C₀ (fun s => Y₅ s.site)) :
    𝞹 C₀ L := by
  have ht : Pulse.trim 𝞷 𝝿 ⊆ 𝞀 := by
    intro P' h'
    obtain ⟨hp',s',hs,hl⟩ := trim_mem.mp h'
    exact trim_mem.mpr ⟨hp',s',closeStock.sub hs,hl⟩
  have ha := a₀.includes
  refine ⟨fun _ hs => a₀.gaps _ (closeStock.sub hs),fun _ hs => a₀.size _ (closeStock.sub hs),
    ⟨fun j => closeStock.mem (ha.1 j) (hp.1 j),
     fun j => closeStock.mem (ha.2.1 j) (hp.2.1 j),
     fun b => closeStock.mem (ha.2.2.1 b) (hp.2.2.1 b),
     fun b => closeStock.mem (ha.2.2.2 b) (hp.2.2.2 b)⟩,
    closeStock.keep,fun _ hs => a₀.known _ (ht hs),fun _ hs => a₀.rate _ (ht hs),
    fun _ hs _ hd => a₀.separate _ (ht hs) _ (ht hd),
    fun _ hs => a₀.entry _ (ht hs),fun _ hs => a₀.exit _ (ht hs),
    fun _ hs => a₀.opens _ (ht hs)⟩

end AH.Census.Group
