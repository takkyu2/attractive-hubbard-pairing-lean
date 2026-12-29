module

public import Pairing.LooseGeom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weakly coupled long tiles preserve the unmodified exponential weight -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

variable {κ : Type} [Fintype κ] {f q : κ → Point X I (side n)}
  {s : ℝ}

open Wick.Clock
variable {j : κ → σ}
local notation "H₀" => raisedLinks Λ f q s
local notation "P" => pieces H₀ A
local notation "xs" => x Λ A
local notation "ys" => y Λ A
local notation "xt" => ((recode Λ H₀ A) ∘ xs)
local notation "yt" => ((recode Λ H₀ A) ∘ ys)
local notation "R₀" => (Y^51)

theorem loose_array (hd : Geometry d) (hd' : ∀ x y, d x y ≤ length g x y)
    (hb : 1 ≤ b) (hy : b^4 ≤ Y) (hs : Steep d b s)
    (gs : Vacancies A Λ j f q) (hh : Tiled (finePins I T) Λ A)
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L)
    (hq : ∀ z ∉ Set.range j, Piece.regular R₀ (pieces Λ A z))
    (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L) (z : Label m X) :
    Loose P xt yt (fun i => (b^10)^d (π₀ (position H₀ A i)) z)
      (fun i => (b^10)^d (π₀ (origin H₀ A i)) z) (Y^10) := by
  have hy₀ := (one_le_pow₀ hb).trans hy
  refine ⟨fun _ => by positivity,fun _ => by positivity,one_le_pow₀ hy₀,?_,?_⟩
  · rintro ⟨a,i⟩ ⟨a',i'⟩ e
    change a = a' at e
    subst a'
    have hr := gs.regular hh hs.1 (one_le_pow₀ (n := 51) hy₀) hq
    rw [basic,joint_inverse _ (fun z => Piece.nz (hr z)),blockDiagonal'_apply_eq]
    rcases loose_ports hs.1 gs hh hl hq a i i' with hv|hv
    · exact .inl (moderate_step hd hb hy z ((hd' _ _).trans
        (label_close g hL ht hv)))
    right
    exact steep_step hs hb hy₀ z _ _ hv
  intro i
  simp only [Function.comp_apply,recode_origin,recode_position]
  exact moderate_step hd hb hy z ((hd' _ _).trans ((pulse_span g (nonzero i)).trans
    (by decide : 1 ≤ 4)))

end AH.Sweep.Beacon
