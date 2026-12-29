module

public import Pairing.CropEvent
public import Pairing.WordReplay

/-! # Recovering the two paid letters from the program of one path -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}

open Wick.Clock.ArrayCore
variable [Fintype B] {b₁ b₂ α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)}
  {i₁ i₂ : Deck e I F c S D T L} {l' : ℕ} {G : Spectral.Grid δ (side l')}
  {Y₁ Y₂ Y₃ : Finset X} {x y : X} {r : ℝ}
local notation "𝓜" => taggedAt e I F c S D T L

variable [Nonempty J] {s : Scripts Unit B I} {w : Windows D s}
    {f : MarkSlot s → Deck e I F c S D T L}
    {E : Finset (Deck e I F c S D T L)} {u : Unit → X}

theorem JumpRoster.solo_letter (g : Scan e δ F c S D T K L h)
    (r : JumpRoster e I F c S D T L E (replay e δ D u s) w f)
    (ha : 𝓜 b₁ i₁) (he : i₁ ∈ E) : s () b₁ ≠ none := by
  obtain ⟨q,d,hq,hs,_⟩ := ha
  obtain ⟨a,ha⟩ := r.cover i₁ he q d hq
  obtain ⟨q',d',he',hs',_⟩ := (r.fires a).tags
  rw [ha,hq] at he'
  obtain ⟨rfl,rfl⟩ := Placed.move.inj he'
  have h₁ : slotOf s a = b₁ := hs'.bin g.layout hs
  have h₂ : crew s a = () := rfl
  rw [← h₁,← h₂]
  exact a.property

end AH.Census.Group
