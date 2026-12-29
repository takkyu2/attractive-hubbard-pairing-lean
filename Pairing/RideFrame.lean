module

public import Pairing.RideCharge

/-! # Clock slack, spatial interior and record conditions independent of the chosen seeds -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {p : Fin l → X → ℝ} {u : ℕ}

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ q γ : ℝ}
    {T : Record X (side n)} {E E' : Finset (Record X (side n))}
    {φ : X → Record X (side n) → ℝ}
    {f : X → Word V I → Word W I → ℝ}

variable {m : ℕ} [NeZero m] {Y₁ : Finset X} {T₁ : ℝ}

variable {Y₂ : Finset X} {z₀ : Fin (side n)}
local notation "V₀" => Fintype.card X
local notation "𝔠" => clearing e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z'

open Wick.Clock.ArrayCore

structure Sight (G : Spectral.Grid δ (side l')) (Y : Finset X) (a₁ a₂ z₀ : Fin (side n))
    (θ : ℝ) (Z : Finset (Label m' X)) (k' Z₁ : ℕ) : Prop where
  left : a₁ < z₀
  right : z₀ ≤ a₂
  gap : a₂.val = a₁.val + 2*short θ (side n)
  slack : a₂.val + 2*Fintype.card X < side n
  inner : ∀ τ x, pinSlot X I a₁ < τ → τ ≤ pinSlot X I a₂ → x ∈ Y → fence Z k' (τ,x) = 0
  faces : ∀ v u : Fin (side n), a₁ ≤ v → v.val ≤ a₁.val + 2*Fintype.card X →
    a₂ ≤ u → u.val ≤ a₂.val + 2*Fintype.card X → ∀ x ∈ Y, ∀ y ∈ Y,
      let l := (Sweep.tick (Sweep.width X I) v,x)
      let r := (Sweep.tick (Sweep.width X I) u,y)
      fence Z k' l = 0 ∧ fence Z k' r = 0 ∧
        Beacon.length G (labelAt m' k' r) (labelAt m' k' l) ≤ Z₁

structure Ready (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (t U μ β η : ℝ) (K L h : ℕ)
    (i : I) (G : Spectral.Grid δ (side l')) (α₁ α₂ : B) (a₁ a₂ z₀ : Fin (side n))
    (k' a : ℕ) (Z Z' : Finset (Label m' X)) (T : Record X (side n)) : Prop where
  prepared : Prepared e δ F c S D T K L h t U β η
  buffered : deep δ T (origin (lines δ t U μ β T) (display e I F c S D T L))
    (position (lines δ t U μ β T) (display e I F c S D T L)) L a (fence Z k')
  rim : perimeter m' k' (spacetime δ t U μ β i T)
    (origin (lines δ t U μ β T) (display e I F c S D T L))
    (position (lines δ t U μ β T) (display e I F c S D T L)) ⊆ Z'
  pos : Z'.Nonempty
  visible : ∀ z ∈ Z', ¬Beacon.hidden G (shadow G t U μ β (dilate t U) i m' k' T) z
  early : Station e F c S D T L α₁ a₁
  late : Station e F c S D T L α₂ a₂
  distinct : α₁ ≠ α₂
  empty : T z₀ = none
  free₁ : idleRows (Fintype.card X) a₁ T
  free₂ : idleRows (Fintype.card X) a₂ T

local notation "𝓑" => Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁
local notation "𝓕" => Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z'

omit [Fintype J] [Nonempty J] in
theorem Ready.clear (h : 𝓕 T) (s : 𝓑) (hl : l ≤ V₀) (hv : nearFaces a₁ a₂ z₁ z₂)
    (x y : Fin l → X) (hx : ∀ j, x j ∈ Y₂) (hy : ∀ j, y j ∈ Y₂) :
    𝔠 z₁ z₂ x y T := by
  obtain ⟨ha,hb⟩ := hv.spare_both hl h.free₁ h.free₂
  have hh j := s.faces _ _ (hv.1 j).1 ((hv.1 j).2.trans (by omega))
    (hv.2 j).1 ((hv.2 j).2.trans (by omega)) _ (hx j) _ (hy j)
  exact ⟨h.prepared,h.buffered,h.rim,h.pos,h.visible,h.early,h.late,h.distinct,ha,hb,
    fun j => (hh j).2.1,fun j => (hh j).1,fun j => (hh j).2.2⟩

end AH.Census.Group
