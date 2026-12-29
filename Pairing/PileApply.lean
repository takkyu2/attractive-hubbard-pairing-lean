module

public import Pairing.PileReceipt

/-! # Recovering all changes from spatially separated issued edits -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

variable {C : Type} [Fintype C] [Nonempty C] {κ : C → Type} [∀ c, Fintype (κ c)]
    {S B : C → Finset (Label m X)} {V : C → Finset X}
    {f h : ∀ c, κ c → Point X I (side n)} {W : C → Point X I (side n) → Prop}
    {p : C → ℝ}
local notation "𝓑" => Bounds δ t U μ β ν H b' R L h₀ a m k D
local notation "𝓡" => issued δ t U μ β H i T G M K L a k D R
local notation "𝓕" => forced δ t U μ β i (row f) (row h)

set_option maxHeartbeats 600000 in
theorem Bounds.compare (b : 𝓑) (hg : Collection.apart δ V)
    (hd : ∀ c d, c ≠ d → Disjoint (V c) (V d))
    (hp : ∀ c, 𝓡 (S c) (B c) (V c) (f c) (h c) (W c) (p c)) :
    original δ t U μ β i T ≤ (∏ c, p c) * 𝓕 (toggle (fun z => ∃ c, W c z) T) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  have hT := (hp c).1
  choose σ F A E l r hs using (fun c => (hp c).2)
  let _ : ∀ c, Fintype (σ c) := F
  have hi : inside V A := fun c => (hs c).2.1
  have he : onPins I T (marks (row A) (Bundle.collect E) (key r)) (fun z => ∃ c, W c z) := by
    intro z d hz
    rw [Bundle.marked]
    exact exists_congr fun c => (hs c).2.2.1 z d hz
  have h₁ := pay (K := fun _ => K) (M := fun _ => M)
    b.he b.hk b.hI b.hsim b.ht b.hβ b.hu b.hn b.hv b.hμ b.hy b.hbb b.hyb b.hw b.he₀
    b.hd₀ b.hgap hT b.hS (b.hm _) b.hμ' hg hd hi (fun c => (hs c).1)
  rw [he.toggle_eq] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (forced_nn (b.hm _)))
  exact prod_le_prod₀ (fun _ _ => mul_nonneg
    (prod_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le) (fun c _ => (hs c).2.2.2)

end AH.Sweep.Panel.Collection
