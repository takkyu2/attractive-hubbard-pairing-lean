module

public import Pairing.HullPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A metric bound on a source tile from its forced endpoints -/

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

open Clock

omit [Fintype σ] [LinearOrder σ] in
theorem vacancy_direct (hg : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    {s : σ} (hs : Detached A Λ s u v)
    (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L)
    (hv : (A s).valid (finePins I T))
    (hl : (foot I T (A s)).card ≤ 4*L)
    (hd : d (π₀ u) (π₀ v) ≤ D) :
    ∀ i j : ((A s).tile Λ).Port,
    d (π₀ ((A s).target Λ i)) (π₀ ((A s).source Λ j)) ≤ D+8 := by
  obtain ⟨x,y,he,⟨p,rfl⟩,⟨q,rfl⟩,_⟩ := hs.opening
  rw [he] at hv hl ⊢
  rw [move_foot] at hl
  have hx := (track_le T x false).le.trans ((card_le_card subset_union_left).trans hl)
  have hy := (track_le T y true).le.trans ((card_le_card subset_union_right).trans hl)
  have a : ∀ w, onSpan x w → d (π₀ w) (π₀ (x.pos p)) ≤ 4 :=
    fun _ h => (hv₀ _ _).trans (label_close g hL ht (near_quiet hv.1 hx h (on_pos _ p)))
  have a₂ : ∀ w, onSpan y w → d (π₀ w) (π₀ (y.pos q)) ≤ 4 :=
    fun _ h => (hv₀ _ _).trans (label_close g hL ht (near_quiet hv.2.1 hy h (on_pos _ q)))
  have aux {c e w z : Label m X} (h : d c e ≤ D)
      (h₁ : d w c ≤ 4) (h₂ : d z e ≤ 4) : d w z ≤ D+8 := by
    have h₃ := hg.tri w c z
    have h₄ := hg.tri c e z
    rw [hg.swap z] at h₂
    omega
  intro i j
  have hh := (Placed.owns_iff Λ (.move x y) _).mpr ⟨j,rfl⟩
  change Clock.Span.JoinedIdx x y at i
  cases i with
  | inl i =>
    rcases hh with hh|hh
    · exact (hv₀ _ _).trans ((label_close g hL ht (near_quiet hv.1 hx (on_pos x i) (on_owns hh))).trans (by omega))
    exact aux hd (a _ (on_pos x i)) (a₂ _ (on_owns hh))
  | inr i =>
    rcases hh with hh|hh
    · rw [hg.swap]
      exact aux hd (a _ (on_owns hh)) (a₂ _ (on_pos y i))
    exact (hv₀ _ _).trans ((label_close g hL ht (near_quiet hv.2.1 hy (on_pos y i) (on_owns hh))).trans (by omega))

omit [Fintype σ] [LinearOrder σ] in
theorem direct_from_endpoints (hg : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    {κ : Type} {f h : κ → Point X I (side n)} {j : κ → σ}
    (gs : Vacancies A Λ j f h)
    (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L)
    (hh : Tiled (finePins I T) Λ A)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (gq : ∀ i ∉ Set.range j, Piece.regular (Y^51) (pieces Λ A i))
    (hd : ∀ i, d (π₀ (f i)) (π₀ (h i)) ≤ D)
    (hb : 1 ≤ b) (hy : b^(D+8) ≤ Y) : DirectTiles (δ := δ) d b k t U μ β T A := by
  intro s x y
  refine (pow_le_pow_right₀ hb ?_).trans hy
  by_cases hs : s ∈ Set.range j
  · obtain ⟨i,rfl⟩ := hs
    exact vacancy_direct g hg hv₀ (gs.gap i) hL ht (hh.valid _) (hl _) (hd i) x y
  exact (hv₀ _ _).trans ((label_close g hL ht (near_tile (hh.valid s) (gq s hs) (hl s) x y)).trans (by omega))

end AH.Sweep.Beacon
