module

public import Pairing.EditionSorted

/-! # Select a representative from each occupied key with no factorial penalty -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
local notation "𝒯" => Record X (side n)
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}
local notation "𝑲" => (Edition.keys P key)
local notation "𝑱" => (↥𝑲)
variable [Fintype Ω]
namespace Edition
variable {D₀ : Edition C ↥(Edition.keys P key) Ω δ n t U μ β i₀}
    {j j' : ↥(Edition.keys P key)}

theorem choose_sorted (α : Mean Ω)
    (hM : ∀ T : 𝒯, 0 ≤ Records.mass U β T)
    (A : Ω → 𝒯 → Scene C X I n → Prop)
    (h : ∀ x T, P x T → ∃ s : Scene C X I n, s.Verified δ t U μ β i₀ ∧
      s.Classifies (key x) (key x none T) ∧ A x T s) :
    ∃ D₀ : Edition C 𝑱 Ω δ n t U μ β i₀,
      D₀.Sorted ∧ (∀ x, D₀.prob x = Quotas.prob α x) ∧
      ∀ j, ∃ T, P (D₀.coin j) T ∧ key (D₀.coin j) none T = j.val.2 ∧
        A (D₀.coin j) T (D₀.scene j) := by
  have hh (j : 𝑱) : ∃ s : Scene C X I n, s.Verified δ t U μ β i₀ ∧
      s.Classifies (key j.val.1) j.val.2 ∧
      ∃ T, P j.val.1 T ∧ key j.val.1 none T = j.val.2 ∧ A j.val.1 T s := by
    obtain ⟨T,hp,hk⟩ := mem_keys.mp j.property
    obtain ⟨s,hv,hs,ha⟩ := h _ T hp
    exact ⟨s,hv,hk ▸ hs,T,hp,hk,ha⟩
  choose s hs using hh
  have hn : ∑ x, Quotas.prob α x = 1 := by
    simpa only [mul_one] using (Quotas.integral α (fun _ => 1)).trans (α.const _)
  exact ⟨⟨s,fun j => j.val.1,Quotas.prob α,Quotas.prob_nn α,hn,hM,fun j => (hs j).1⟩,
    ⟨fun _ => rfl,fun j => (hs j).2.1⟩,fun _ => rfl,fun j => (hs j).2.2⟩

end Edition

end AH.Fibre.Lane
