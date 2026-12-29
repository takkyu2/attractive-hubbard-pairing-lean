module

public import Pairing.PanelSize
public import Pairing.ExcessRow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dilated weight of a pulse and isolation of charged intervals -/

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

/-- Only an edge from an excess row to a shortage column can have both
amplification factors. Equal charges can occur side by side at a cut. -/
def isolated (δ : I → X) (T : Record X N) (A : σ → Placed (Depth N (width X I)) X) :=
  ∀ j k, ∀ s d s' d', A j = .move s d → A k = .move s' d' →
    ∀ u : Fin N, ∀ a : Arc X I, (u,src δ a) ∈ foot I T (.quiet s false) →
    (u,dst δ a) ∈ foot I T (.quiet d' true) → j = k

omit [LinearOrder σ] in
theorem moving {i : σ} (hp : (P i).charged = true) :
    ∃ s d, A i = .move s d := by
  unfold pieces at hp
  cases he : A i with
  | quiet s p => rw [he] at hp; contradiction
  | move s d => exact ⟨s,d,rfl⟩

theorem cannot (h : Tiled ℛ Λ A) (_hd : Simple δ) (hi : isolated δ T A)
    (i : E) {a : Arc X I} (ha : gate i = .inl a) :
    i ∉ impacted P xs ∩ enhanced P ys := by
  simp only [impacted,enhanced,mem_inter,mem_filter,mem_univ,true_and]
  rintro ⟨hx,hy⟩
  obtain ⟨s,d,hs,k,hs₁⟩ := Placed.excess_pos (L := Λ) (A (ys i).1) (ys i).2 hy
  obtain ⟨s',d',hs',j,hd₁⟩ := Placed.shortage_pos (L := Λ) (A (xs i).1) (xs i).2 hx
  change origin Λ A (ys i) = s.pos k at hs₁
  change position Λ A (xs i) = d'.pos j at hd₁
  rw [(decode i).2.2.1,ha] at hs₁
  rw [(decode i).2.2.2.1,ha] at hd₁
  have hv := h.valid (ys i).1
  have hv' := h.valid (xs i).1
  rw [hs] at hv
  rw [hs'] at hv'
  have hu := unmarked (timed δ t U μ β T) i
  have he : (ys i).1 = (xs i).1 := by
    apply hi _ _ _ _ _ _ hs hs' (stage i) a
    · refine mem_filter.mpr ⟨mem_univ _,(decode i).1,gate i,?_⟩
      change s.contains (gateSlot (stage i) (gate i),src δ a)
      rw [stamp]
      exact (hv.1.column_iff hu).mpr ⟨k,hs₁⟩
    refine mem_filter.mpr ⟨mem_univ _,(decode i).1,gate i,?_⟩
    change d'.contains (gateSlot (stage i) (gate i),dst δ a)
    rw [stamp]
    exact (hv'.2.1.column_iff hu).mpr ⟨j,hd₁⟩
  exact cross_charges (i := ys i) (j := xs i) (weight_ne _ _ _) hy hx he

variable {r : ℝ}

theorem charge_eq (i : E) :
    Wick.Clock.price P xs ys wt r i =
      Wick.Clock.mass (impacted P xs) (enhanced P ys) r wt i := by
  unfold Wick.Clock.price
  congr 1

theorem cost (h : Tiled ℛ Λ A) (hd : Simple δ) (hi : isolated δ T A)
    (ht : 0 < t) (hb : 0 < β) (hr : 1 ≤ r) (hu : |μ+U/2| * r ≤ t) (i : E) :
    price P xs ys wt r i ≤ dt N * β * t := by
  have h₀ : 0 ≤ dt N := by unfold dt; positivity
  rw [charge_eq,Wick.Clock.mass,cost_eq]
  cases ha : gate i with
  | inl a =>
    rw [factor,ite_eq_right (cannot h hd hi i ha),mul_one]
    change |dt N * (β * t)| ≤ _
    rw [abs_of_nonneg (by positivity),mul_assoc]
  | inr z =>
    change |dt N * (β * (μ+U/2))| * _ ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_pos hb,← mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h₀ hb.le)
    apply le_trans _ hu
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold factor
    split <;> simp [hr]

end AH.Sweep.Panel
