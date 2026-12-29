module

public import Pairing.RideFrame

/-! # Realizing the factorial moment hypotheses on occupied components -/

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
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z'

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ q γ : ℝ}
    {T : Record X (side n)} {E E' : Finset (Record X (side n))}
    {φ : X → Record X (side n) → ℝ}
    {f : X → Word V I → Word W I → ℝ}
local notation "Y" => dilate t U
local notation "𝒴" => Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b'

variable {m : ℕ} [NeZero m] {Y₁ : Finset X} {T₁ : ℝ}

variable {Y₂ : Finset X} {z₀ : Fin (side n)}
local notation "φ₀" => charges w e δ F c S D L a₁ a₂ z₀ Y₂ f
local notation "V₀" => Fintype.card X

local notation "𝓑" => Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁
local notation "𝓕" => Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z'

omit [NeZero m] in
set_option maxHeartbeats 360000 in
theorem Survey.realize (z : 𝒴) (s : 𝓑) (hm : MidClock w D z₀) (hy : Y₁ ⊆ Y₂)
    (he : ∀ T ∈ E, 𝓕 T) (hcap : ∀ T ∈ E, capped G Y₁ z₀ m A T)
    (k : ℕ) (o : Fin k ↪ X) (ho : ∀ j, o j ∈ Y₁) (hl : Excess.live E φ₀ o) :
    localCap G o m A ∧ ∃ (u : ℕ) (z₁ z₂ : Fin k → Fin (side n)),
      u ≤ long k 0 θ (side n) ∧ faceSlots u (short θ (side n)) z₁ z₂ ∧
      ∀ T ∈ E, (∀ j, φ₀ (o j) T ≠ 0) → ∃ x y b, 𝓔 z₁ z₂ x y b T ∧
        ∀ j, seeded w δ (x j) (o j) (f (o j)) (b.1 j) = φ₀ (o j) T := by
  have hk : k ≤ V₀ := by simpa using Fintype.card_le_of_injective o o.injective
  obtain ⟨ha,z₁,z₂,hz,hv⟩ := fix_faces s.gap (k := k)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _).trans s.slack.le)
  refine ⟨capped.active w hcap ho hl,a₁.val,z₁,z₂,ha,hz,?_⟩
  intro T hT hφ
  have hc (j) := charged w (hφ j)
  obtain ⟨x,y,b,hb,hx⟩ := z.extract w hm ((he _ hT).clear s hk hv) s.inner
    (he _ hT).empty s.left s.right (q := o) (fun j => hy (ho j)) hc
  refine ⟨x,y,b,hb,fun j => ?_⟩
  simp only [charges,ite_eq_left (hc j),(hx j).1,seeded,ite_eq_left (hx j).2]

end AH.Census.Group
