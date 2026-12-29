module

public import Pairing.SubRead
public import Pairing.OrderedBin

/-! # Calibration of each observed subfamily from the parent pin data -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {J X I C : Type} [AddCommGroup X] {e : J ↪ X} {δ : I → X}
  {F : J → C} {c : C} {n : ℕ} {b : Bin n} {R R' : Tape n J}
  {L h K : ℕ} {x η t U β D₀ : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] {D : B → Bin n}
  {D' : A → Bin n} {f : A → B} {S S' : Finset (Coord n)} {T : Record X (side n)}
local notation "𝖣₀" => (D ∘ f)
local notation "𝖱₁" => (projected e S' T)
local notation "ℙ₀" => (Prepared e δ F c S D T K L h t U β η)
local notation "ℙ₁" => (Prepared e δ F c S' 𝖣₀ T K L h t U β η)

theorem Prepared.restrict (hp : ℙ₀) (he : Ribbon S D L) (hi : Function.Injective f)
    (he' : Ribbon S' 𝖣₀ L) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hf : Fine D₀ η (dilate t U))
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (hη : 0 < η) (hm : ∀ b, D₀ ≤ duration (D b).indices (β*scale t U)) :
    ℙ₁ := by
  have hr := hp.clean.piece (R' := 𝖱₁) hi
    (fun b => match_on (he.fill.1.sub _) (he'.fill.1.sub b))
  exact ⟨hr,hr.physical ht hU hβ hf hg hη (fun b => hm (f b)),hp.loss⟩

end AH.Census.Group
