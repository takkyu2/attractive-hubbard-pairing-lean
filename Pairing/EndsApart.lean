module

public import Pairing.EndsParallel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of two patches follows from separation of their row and column labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "th" => (h = head δ ∨ h = tail δ)

variable {B : Finset (Label m X)} {s : ℕ}

variable (G : Lookout δ t β b Y k d T A A' u v u' v' χ S)

variable {ξ ζ : Type} [Fintype ξ] [Fintype ζ] [DecidableEq ξ] [DecidableEq ζ]
    {r₀ c₀ : ξ → Point X I (side n)} {r₁ c₁ : ζ → Point X I (side n)}
    {A₂ A₃ : Board X I n} {ψ : Point X I (side n) → ℝ}
variable (D : Lookout δ t β b Y k d T A A₂ r₀ c₀ r₁ c₁ ψ B)

def touches (k : ℕ) (u v : ι → Point X I (side n)) (S : Finset (Label m X))
    (x : Label m X) :=
  x ∈ S ∨ (∃ i, labelAt m k (u i) = x) ∨ ∃ j, labelAt m k (v j) = x

include G

theorem Lookout.off {p : Point X I (side n)} (hp : ¬ touches k u v S (π₁ p)) (j : ι) :
    A p (v j) = 0 := by
  have he : p ∉ Set.range u := fun ⟨i,hi⟩ => hp (.inr (.inl ⟨i,by rw [hi]⟩))
  by_contra hn
  have hz : exposure A u v p ≠ 0 := by
    rw [exposure,ite_eq_right he]
    exact ne_of_gt ((abs_pos.mpr hn).trans_le (single_le_sum
      (f := fun j => |A p (v j)|) (fun _ _ => abs_nonneg _) (mem_univ j)))
  obtain ⟨x,hx,_⟩ := G.left p hz
  exact hp (.inl (hx ▸ x.property))

include D

theorem Lookout.detached
    (hs : ∀ x, touches k u v S x → ¬touches k r₀ c₀ B x) :
    Patch.Detached A u v r₀ c₀ := by
  constructor
  · rintro i j he
    exact hs _ (.inr (.inl ⟨i,rfl⟩)) (.inr (.inl ⟨j,by rw [he]⟩))
  · rintro i j he
    exact hs _ (.inr (.inr ⟨i,rfl⟩)) (.inr (.inr ⟨j,by rw [he]⟩))
  · exact fun i j => D.off (hs _ (.inr (.inl ⟨i,rfl⟩))) j
  exact fun i j => G.off (fun h => hs _ h (.inr (.inl ⟨i,rfl⟩))) j

end AH.Sweep.Beacon
