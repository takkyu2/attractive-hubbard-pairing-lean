module

public import Pairing.RoadCover

/-! # All detected background signals and local obstructions are represented by the observed paths -/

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
local notation "𝕒" => (fun b => Bin.first (A b))
local notation "𝕔" => (Ribbon S A L)
local notation "𝕙" => (Road δ T A φ base V)

variable {z : J → X} {m : J → Word B I}
local notation "𝖋" => (Traffic.reflects 𝕙 δ 𝕒 W z m)

def EndBits (δ : I → X) (T : Record X (side n)) (A : B → Bin n)
    (φ : Node X I (side n) → ℝ) (W : X → Prop) (z : J → X) (m : J → Word B I) :=
  ∀ b x, W x →
    (Detected T φ (A b) x false ↔ ∃ j, site δ (fun i => (A i).first) (z j) (m j) (A b).first = x) ∧
    (Detected T φ (A b) x true ↔ ∃ j, site δ (fun i => (A i).first) (z j) (m j) ((A b).first+1) = x)

def RecordsMoves (δ : I → X) (T : Record X (side n)) (A : B → Bin n)
    (base : Finset (Block X I n)) (W : X → Prop) (m : J → Word B I) :=
  ∀ b x, W x → Disturbed δ T (A b) base x → ∃ j, m j b ≠ none

local notation "𝖉" => (EndBits δ T A φ W z m)
local notation "𝖊" => (RecordsMoves δ T A base W m)

theorem EndBits.reflect (r : 𝕔) (h₁ : 𝖉) (h₂ : 𝖊) (hv : ∀ x, W x → V x) : 𝖋 := by
  constructor
  · intro k' x' hx hp
    obtain ⟨b',⟨rfl,he⟩|⟨rfl,he⟩⟩ := of_decide_eq_true hp
    · exact (h₁ b' _ hx).1.mp he
    exact (h₁ b' _ hx).2.mp (he.resolve_right (not_not.mpr (hv _ hx)))
  intro b' x' hx hw
  rcases hw with he|hn|hd|ht
  · exact .inr he
  · exact (hn (hv x' hx)).elim
  · left
    by_contra! h
    apply hd
    rw [(h₁ b' x' hx).1,(h₁ b' x' hx).2]
    apply exists_congr
    intro j
    exact iff_of_eq (congrArg (· = x') (fixed_step (x := z j) (δ := δ)
      (k := (A b').first + 1) (rank_first r) (h j) (by simp)).symm)
  exact .inl (h₂ b' x' hx ht)

end AH.Census.Group.Heat.Motion.Passage
