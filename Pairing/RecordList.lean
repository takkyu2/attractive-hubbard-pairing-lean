module

public import Pairing.RecordPaid
public import Pairing.Tax
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Any list of observed seeds contributing to an electronic factorial moment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {p : Fin l → X → ℝ} {u : ℕ}
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ q γ : ℝ}
    {E E' : Finset (Record X (side n))}
    {φ : X → Record X (side n) → ℝ}
    {f : X → Word V I → Word W I → ℝ}
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "W₁" => original δ t U μ β i
local notation "𝒵" => AH.Z δ t U μ β
local notation "𝒞" => perScan (Fintype.card I) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y
    (dt (side n)*(β*U/2)) 𝒵
local notation "𝓡" => perSeed I H η R Y ν Δ σ r
local notation "𝒲" => weighted G (v₀ ∘ w.first) (v₀ ∘ w.second) (bias σ)
local notation "𝒴" => Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b'

variable {o : Fin l → X}

set_option maxHeartbeats 280000 in
theorem Survey.listed (z : 𝒴)
    (hf : fundedLaw δ t U μ β i (seeds G o (bias σ)) r (𝒵*r^l) θ (side n))
    (hu : u ≤ long l 0 θ (side n)) (hz : faceSlots u (short θ (side n)) z₁ z₂)
    (hr : 0 ≤ r) (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*v₀ b ≤ 1)
    (ha : σ^2 ≤ ∑ a, v₀ (w.early a)) (hc : σ^2 ≤ ∑ c, v₀ (w.late c))
    (hp : ∀ x m n, 0 ≤ f x m n)
    (hv : ∀ T ∈ E, (∀ j, φ (o j) T ≠ 0) →
      ∃ x y b, 𝓔 x y b T ∧
        ∀ j, seeded w δ (x j) (o j) (f (o j)) (b.1 j) = φ (o j) T) :
    Excess.listed W₁ E φ o ≤ 𝒞 * ∏ j, (𝓡 * 𝒲 (f (o j))) := by
  have h₀ (T : Record X (side n)) : 0 ≤ W₁ T :=
    mul_nonneg (z.hpos _) (sq_nonneg _)
  have he := Z_pos δ t U μ β
  have h := Survey.linear (c := c) (Z := Z) (Z' := Z') (α₁ := α₁) (α₂ := α₂)
    (V := fun _ => V) (W := fun _ => W) (P := fun _ => P) (Q := fun _ => Q)
    (fun _ => w) o z hf hu hz hr (by positivity) hs hL hl
    (fun _ => ha) (fun _ => hc) (fun j => f (o j)) (fun j => hp (o j))
  have hh := Excess.split_cost (I := I) (M := M) (K := K) (s := Z'.card) (l := l)
    (H := H) (η := η) (R := R) (y := Y) (z := L*(dt (side n)*τ₀)) (Z := 𝒵)
    (ν := ν) («Δ» := Δ) (σ := σ) (r := r) (x := dt (side n)*(β*U/2)) (fun j => 𝒲 (f (o j)))
  refine le_trans ?_ (h.trans_eq hh)
  exact record_paid w (o := o) (E := E) (φ := φ) (f := f) 𝓔 h₀ hp hv

end AH.Census.Group
