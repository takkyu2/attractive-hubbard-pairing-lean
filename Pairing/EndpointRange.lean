module

public import Pairing.SourceDecay
public import Pairing.GroupedLinks
import Mathlib.Tactic.Positivity

/-! # A range test involving only the prescribed endpoints -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U
local notation "P₀" => envelope (length (m := m) g) Y

local notation "P₂" => envelope (length (m := m) g) b
variable {W : SqR (Point X I (side n))}

variable {D : ℕ}
open Clock

theorem label_close (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L)
    (hc : close δ T L u v) : length g (π₀ u) (π₀ v) ≤ 4 := by
  have hr := hc.flip.radius_le (space_lip g u.2) u
  rw [centered (separation_self g _)] at hr
  exact (length_age g hL ht u v).trans (by omega)

omit [Fintype σ] [LinearOrder σ] in
theorem vacancy_span {s : σ} (hs : Detached A Λ s u v)
    (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L)
    (hv : (A s).valid (finePins I T))
    (hl : (foot I T (A s)).card ≤ 4*L)
    (hd : length g (π₀ u) (π₀ v) ≤ D) :
    ∀ i j : ((A s).tile Λ).Port,
    length g (π₀ ((A s).target Λ i)) (π₀ ((A s).source Λ j)) ≤ D+8 := by
  obtain ⟨x,y,he,⟨p,rfl⟩,⟨q,rfl⟩,_⟩ := hs.opening
  rw [he] at hv hl ⊢
  rw [move_foot] at hl
  have hx := (track_le T x false).le.trans ((card_le_card subset_union_left).trans hl)
  have hy := (track_le T y true).le.trans ((card_le_card subset_union_right).trans hl)
  have a : ∀ w, onSpan x w → length g (π₀ w) (π₀ (x.pos p)) ≤ 4 :=
    fun _ h => label_close g hL ht (near_quiet hv.1 hx h (on_pos _ p))
  have d : ∀ w, onSpan y w → length g (π₀ w) (π₀ (y.pos q)) ≤ 4 :=
    fun _ h => label_close g hL ht (near_quiet hv.2.1 hy h (on_pos _ q))
  have aux {c e w z : Label m X} (h : length g c e ≤ D)
      (h₁ : length g w c ≤ 4) (h₂ : length g z e ≤ 4) : length g w z ≤ D+8 := by
    have h₃ := length_triangle g w c z
    have h₄ := length_triangle g c e z
    rw [length_swap g z] at h₂
    omega
  intro i j
  have hh := (Placed.owns_iff Λ (.move x y) _).mpr ⟨j,rfl⟩
  change Clock.Span.JoinedIdx x y at i
  cases i with
  | inl i =>
    rcases hh with hh|hh
    · exact (label_close g hL ht (near_quiet hv.1 hx (on_pos x i) (on_owns hh))).trans (by omega)
    exact aux hd (a _ (on_pos x i)) (d _ (on_owns hh))
  | inr i =>
    rcases hh with hh|hh
    · rw [length_swap]
      exact aux hd (a _ (on_owns hh)) (d _ (on_pos y i))
    exact (label_close g hL ht (near_quiet hv.2.1 hy (on_pos y i) (on_owns hh))).trans (by omega)

omit [Fintype σ] [LinearOrder σ] in
theorem short_from_endpoints {κ : Type} {f h : κ → Point X I (side n)} {j : κ → σ}
    (gs : Vacancies A Λ j f h)
    (hL : 8*L+1 ≤ k) (ht : (occupiedSteps T).card ≤ L)
    (hh : Tiled (finePins I T) Λ A)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (gq : ∀ i ∉ Set.range j, Piece.regular (Y^51) (pieces Λ A i))
    (hd : ∀ i, length g (π₀ (f i)) (π₀ (h i)) ≤ D)
    (hb : 1 ≤ b) (hy : b^(D+8) ≤ Y) : ShortTiles g b m k t U μ β T A := by
  intro s x y
  refine (pow_le_pow_right₀ hb ?_).trans hy
  by_cases hs : s ∈ Set.range j
  · obtain ⟨i,rfl⟩ := hs
    exact vacancy_span g (gs.gap i) hL ht (hh.valid _) (hl _) (hd i) x y
  exact (label_close g hL ht (near_tile (hh.valid s) (gq s hs) (hl s) x y)).trans (by omega)

end AH.Sweep.Beacon
