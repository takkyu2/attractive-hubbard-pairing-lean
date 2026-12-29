module

public import Pairing.RideJunction

/-! # The union of the inner observations is itself a tiling with strictly directed paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "ℛ" => finePins I T

variable [Fintype B] {P : Block X I n}
local notation "ℳ" => watched δ S D T L
local notation "𝒩" => (lines δ 0 0 0 0 T)

abbrev Granted (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) :=
  {P : Block X I n // watched δ S D T L P}

def tableau (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) :
    Granted δ S D T L → Block X I n := Subtype.val

local notation "ℬ" => Granted δ S D T L
local notation "ℬ₁" => tableau δ S D T L

theorem tableau_valid (i : ℬ) : (ℬ₁ i).valid ℛ := by
  obtain ⟨P,W,K,h,g,hP,_⟩ := i
  exact g.valid ⟨P,hP⟩

theorem tableau_progress : Progress ℬ₁ := by
  rintro ⟨P,W,K,h,g,hP,_⟩
  exact g.progress ⟨P,hP⟩

theorem tableau_tiled : Tiled ℛ 𝒩 ℬ₁ := by
  refine ⟨tableau_valid,?_⟩
  intro z w hn i j he
  apply hn
  apply Subtype.ext
  change ℬ₁ z = ℬ₁ w
  rcases Placed.collision (tableau_valid z) (tableau_valid w) he with hh|⟨s,d,s',d',hz,hw,hc⟩
  · exact hh
  have ha : ℳ (ℬ₁ z) := z.property
  have hb : ℳ (ℬ₁ w) := w.property
  rw [hz] at ha
  rw [hw] at hb
  rw [hz,hw]
  exact ha.sole hb hc

end AH.Census.Group
