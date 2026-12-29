module

public import Pairing.Retain

/-! # Passing the common prepared scan test to local, independently indexed boxes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}
local notation "Φ" => projected e S T
local notation "Ψ" => projected e' S T

namespace Retain
variable (r : Retain e e' F F' c c') [Fintype B] [AddCommGroup X] {δ : I → X}
  {d x : ℝ}
include r

theorem legible (hr : Legible e δ F c D Φ K L h x η) : Legible e' δ F' c' D Ψ K L h x η := by
  refine ⟨⟨fun b => r.pins (hr.read.pins b),fun b => r.move (hr.read.moves b),
    (card_le_card ?_).trans hr.read.count⟩,?_,?_⟩
  · exact fun b hb => mem_filter.mpr ⟨mem_univ b,fun hs =>
      (mem_filter.mp hb).2 (r.quiet hs)⟩
  · obtain ⟨w,hw⟩ := hr.join
    exact ⟨fun z => w z ∘ r.ix,fun b j hj l p hm => hw b _ (r.down j hj) l p (r.marks.mp hm)⟩
  intro b j k hj hk hn
  rw [r.pair]
  exact hr.rates b (r.down _ hj) (r.down _ hk) (r.ix.injective.ne hn)

theorem equipped (hh : Equipped e δ F c S D P V T K L h t U β η)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hη : 0 < η)
    (hf : Fine d η (dilate t U)) (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
    (hD : ∀ b, d ≤ duration (D b).indices (β*scale t U)) :
    Equipped e' δ F' c' S D P V T K L h t U β η := by
  have hs := r.legible hh.seen.clean
  refine ⟨⟨hs,hs.physical ht hU hβ hf hg hη hD,hh.seen.loss⟩,?_,hh.free⟩
  rintro ⟨b,hb,hb',h⟩
  exact hh.still ⟨b,hb,hb',fun hu => h (r.quiet hu)⟩

end Retain
end AH.Census.Group
