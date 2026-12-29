module

public import Pairing.CutMass
import Mathlib.Tactic.Positivity

/-! # The entire pulse mass seen from the interior row set -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Wick.Patch

variable {τ : Type} [Fintype σ] [Fintype τ] {c : τ → Node X I N}

omit [LinearOrder σ] in
theorem line_count (h : Tiled ℛ Λ A) (hc : Function.Injective c) :
    (edges ((Λ).submatrix (origin Λ A) c)).card ≤
      (spread I T A univ).card * (2 * Fintype.card I + 1) := by
  let D := edges ((Λ).submatrix (origin Λ A) c)
  have hh (a : D) : ∃ u l, T u = none ∧
      origin Λ A a.val.1 = (gateSlot u l,tail δ l) ∧ c a.val.2 = (gateSlot u l,head δ l) := by
    have ha : Λ (origin Λ A a.val.1) (c a.val.2) ≠ 0 := (mem_filter.mp a.property).2
    obtain ⟨l,he,hf,hg,_⟩ := entry_exact ha
    obtain ⟨u,hu,hl⟩ := (serviced I T).mp he
    exact ⟨u,l,hu,Prod.ext hl.symm hf,by rw [hl]; exact hg⟩
  choose u g hu hr he using hh
  have hi (i j : D) (h₁ : u i = u j) (h₂ : g i = g j) : i = j := by
    apply Subtype.ext
    apply Prod.ext
    · apply h.row_inj
      rw [hr,hr,h₁,h₂]
    apply hc
    rw [he,he,h₁,h₂]
  rw [← Fintype.card_coe D,← card_univ]
  apply gate_count δ (tail δ) (.inr rfl) u g hi
  intro i _
  have hn : ℛ (gateSlot (u i) (g i)) = none := by
    have hk : Λ (origin Λ A i.val.1) (c i.val.2) ≠ 0 := (mem_filter.mp i.property).2
    rw [hr] at hk
    exact (link_time hk).2
  exact mem_biUnion.mpr ⟨i.val.1.1,mem_univ _,mem_filter.mpr ⟨mem_univ _,hu i,g i,
    (Placed.source_iff Λ (h.valid _) hn).mpr ⟨i.val.1.2,(hr i).symm⟩⟩⟩

theorem line_weight (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (u v : Node X I N) : |Λ u v| ≤ dt N * β * t := by
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  by_cases he : Λ u v = 0
  · rw [he,abs_zero]; positivity
  obtain ⟨l,_,_,_,hh⟩ := entry_exact he
  rw [hh,abs_mul,abs_of_nonneg h₀,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  cases l with
  | inl a => exact (abs_of_pos (by positivity : 0 < β*t)).le
  | inr z =>
    change |β*(μ+U/2)| ≤ _
    rw [abs_mul,abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left hμ hβ.le

omit [LinearOrder σ] in
theorem line_volume (h : Tiled ℛ Λ A) (hc : Function.Injective c)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) :
    Wick.Patch.volume ((Λ).submatrix (origin Λ A) c) ≤ charge I t β (spread I T A univ) := by
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  exact volume_bound _ (by positivity : 0 ≤ dt N*β*t)
    (fun _ _ => line_weight ht hβ hμ _ _) (line_count h hc)

end AH.Sweep.Panel
