module

public import Pairing.GuardScreen
public import Pairing.ClockWatch

/-! # Read the first and last visible background bit at each site in each bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {n : ℕ} {I B X J : Type} [Fintype I] [Fintype B] [Fintype X] [AddCommGroup X]
    {δ : I → X} {A : B → Bin n} {T : Record X (side n)}
    {φ : Node X I (side n) → ℝ} {S : Finset (Coord n)} {L : ℕ} {b b' : B}
    {u : Fin (side n)} {i i' k : ℕ} {p q : Bool} {x y : X} {V W : X → Prop}
    {base : Finset (Block X I n)}
local notation "℘" => (pinSlot X I)
local notation "𝕓" => (A b)
local notation "𝕕" => (T (Bin.stage 𝕓 i))
local notation "𝕖" => (φ (℘ (Bin.stage 𝕓 i),x))

def Signal (T : Record X (side n)) (φ : Node X I (side n) → ℝ)
    (b : Bin n) (x : X) (P : ℕ → Prop) :=
  ∃ i, i < b.len ∧ (∃ p, T (b.stage i) = some (x,p)) ∧ P i ∧
    φ (pinSlot X I (b.stage i),x) ≠ 0

def Detected (T : Record X (side n)) (φ : Node X I (side n) → ℝ)
    (b : Bin n) (x : X) (p : Bool) :=
  Signal T φ b x (if p then Tail T b x else Lead T b x)

def Disturbed (δ : I → X) (T : Record X (side n)) (b : Bin n)
    (base : Finset (Block X I n)) (x : X) :=
  ∃ z ∈ base, Touches T b z ∧ ∃ s, z.leg s ∧ Photo.adjacent δ x s.site

def Road (δ : I → X) (T : Record X (side n)) (A : B → Bin n)
    (φ : Node X I (side n) → ℝ) (base : Finset (Block X I n)) (V : X → Prop) :
    Traffic B X where
  here k x := decide (∃ b, (k = (A b).first ∧ Detected T φ (A b) x false) ∨
    (k = (A b).first+1 ∧ (Detected T φ (A b) x true ∨ ¬V x)))
  wall b x := b ∈ edgeTimes (fun i => (A i).first) ∨ ¬V x ∨
    ¬(Detected T φ (A b) x false ↔ Detected T φ (A b) x true) ∨
    Disturbed δ T (A b) base x

local notation "𝕘" => (Detected T φ 𝕓 x)
local notation "𝕙" => (Road δ T A φ base V)

omit [Fintype B] in
theorem initial_signal (hi : i < (A b).len) (hp : 𝕕 = some (x,p))
    (hl : Lead T 𝕓 x i) : 𝕘 false ↔ 𝕖 ≠ 0 := by
  refine ⟨?_,fun h => ⟨i,hi,⟨p,hp⟩,hl,h⟩⟩
  rintro ⟨i',hi',⟨p',hp'⟩,hl',h⟩
  change Lead T 𝕓 x i' at hl'
  have hn : i' = i := le_antisymm (hl' i p hi hp)
    (hl _ _ hi' hp')
  rwa [hn] at h

omit [Fintype B] in
theorem final_signal (hi : i < (A b).len) (hp : 𝕕 = some (x,p))
    (hl : Tail T 𝕓 x i) : 𝕘 true ↔ 𝕖 ≠ 0 := by
  refine ⟨?_,fun h => ⟨i,hi,⟨p,hp⟩,hl,h⟩⟩
  rintro ⟨i',hi',⟨p',hp'⟩,hl',h⟩
  change Tail T 𝕓 x i' at hl'
  have hn : i' = i := le_antisymm (hl _ _ hi' hp') (hl' i p hi hp)
  rwa [hn] at h

theorem Road.screen : Screen δ T 𝕙 A base :=
  fun z hz _ ht s hs _ hx => .inr (.inr (.inr ⟨z,hz,ht,s,hs,hx⟩))

theorem Road.edges : BoundaryTimes 𝕙 A := fun _ h _ => .inl h

end AH.Census.Group.Heat.Motion.Passage
