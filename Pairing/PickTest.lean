module

public import Pairing.PickMany
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Reading a binary one-person test from each occupied seed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {n l' m' : ℕ} {X I J C B ι : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype ι] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : ι → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ θ γ : ℝ} {x y : ι → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {f : X → Word V I → Word W I → ℝ} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "Δ" => (duration S τ₀)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝒲" => weighted G (v₀ ∘ w.first) (v₀ ∘ w.second) (Heat.bias σ)
local notation "𝓡" => perSeed I H η R Y ν Δ σ 1
local notation "𝓢" => ((1+6*η)^K * Real.exp (walkError (Fintype.card I) 0 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*Fintype.card ι*Δ + walkError (Fintype.card I) (Fintype.card ι) M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))

def flagged (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (L : ℕ) (a₁ a₂ z₀ : Fin (side n))
    (A : Finset X) (test : Word V I → Word W I → Prop) (x : X) (T : Record X (side n)) : Prop :=
  let s := readWord e δ F c S D T L a₁ a₂ z₀ x
  confined e I F c S D L a₁ a₂ z₀ A x T ∧ test (s ∘ w.first) (s ∘ w.second)

variable {π r : ℝ} {test : Word V I → Word W I → Prop}
local notation "p₉" => perSeed I H η R Y ν Δ σ r
local notation "φ₅" => confined e I F c S D L a₁ a₂ z₀ Y₂
local notation "φ₇" => flagged w e δ F c S D L a₁ a₂ z₀ Y₂

local notation "j₄" => Collection.Witness δ t U μ β H i G M K L a k' Z₁ S Z Z' Y₃ Y₁ a₁ a₂ z₀ E
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
    (s : Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁) (hm : MidClock w D z₀)
    (he : ∀ j, F j = c → e j ∈ Y₃)
    (h₀ : ∀ T ∈ E, Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z' T)
    (hs : 1 ≤ σ) (hL : σ ≤ side l')
    (hl : ∀ b, 2*(Fintype.card I:ℝ)*(Heat.ticks D (β*scale t U)) b ≤ 1)
    (ha : σ^2 ≤ ∑ a, (Heat.ticks D (β*scale t U)) (w.early a)) (hc : σ^2 ≤ ∑ c, (Heat.ticks D (β*scale t U)) (w.late c))
include z s hm he h₀ hs hL hl ha hc

omit [Fintype ι] in
set_option maxHeartbeats 610000 in
theorem Survey.binary (hy : Y₁ ⊆ Y₂)
    (hπ : 0 ≤ π) (hcost : p₉ * 𝒲 (fun m n => if test m n then 1 else 0) ≤ π) :
    j₄ (φ₇ test) (Heat.bias σ) r 𝓢 π := by
  let f : X → Word V I → Word W I → ℝ := fun _ m n => if test m n then 1 else 0
  have hp x m n : 0 ≤ f x m n := by unfold f; split; exact zero_le_one; exact le_rfl
  have ht := z.positive_time
  have hn (b) : 0 ≤ v₀ b := by unfold Heat.ticks duration dt; positivity
  have hη := z.hη
  refine ⟨by positivity,hπ,fun _ _ _ _ hh => hh.1.1,fun j => 𝓡 * 𝒲 (f j),
    fun j => mul_nonneg (perSeed_nn _ _ _ _ _ _ _ _ zero_le_one)
      (weighted_nn G (fun _ => hn _) (fun _ => hn _) _ (hp j)),?_,?_⟩
  · intro j
    rw [← mul_assoc,show r*𝓡 = p₉ by unfold perSeed; rw [mul_one,mul_comm]]
    exact hcost
  have hh : (fun j T => if φ₇ test j T then (1:ℝ) else 0) =
      charges w e δ F c S D L a₁ a₂ z₀ Y₂ f := by
    funext j T
    by_cases hj : φ₅ j T <;> simp [flagged,charges,f,hj]
  rw [hh]
  exact z.factorial_local w s hm he h₀ hs hL hl ha hc hp hy

end AH.Census.Group
