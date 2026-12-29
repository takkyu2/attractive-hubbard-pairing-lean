module

public import Pairing.CutInsertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform cut estimates from the electronic Hamiltonian in two and three dimensions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Supply
open GibbsTrace Spectral Cell Swarm

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {n w k : ℕ} [NeZero w] {g : Grid δ n}
  {A : Op X} {ρ β r : ℝ} {S : Finset X} {d : X → ℝ} {p : Fin k → X → ℝ}


def Estimate (g : Grid δ n) (w : ℕ) (ρ t U μ β : ℝ) : Prop :=
  ∀ (k : ℕ) (s D r : ℝ) (p : Fin k → X → ℝ) (B : Single X)
    (F : (Fin k → X) → (Fin k → X) → ℝ) (L : ℝ),
    s ∈ Set.Icc 0 (β/2) → 0 ≤ D → 0 < r → 10^11*D*ρ ≤ r →
    (∀ i x, 0 ≤ p i x) → (∀ i, ∑ x, p i x ≤ 1) →
    (∀ z, 2^Fintype.card I * (2*D*reach p z) ≤ r) →
    (∀ z x, Covers g w z x → reach p x ≤ D*reach p z) →
    Bound B 1 → 0 ≤ L → (∀ x y, F x y ≤ L * law p x * law p y) →
    ∑ x, ∑ y, F x y * marked δ t U μ β s B x y ≤ L * (2*r^k)

theorem estimate {t U μ : ℝ} (hw : 4*w ≤ n) (hU : 0 ≤ U) (hρ : 0 ≤ ρ)
    (hl : Law g w ρ β (H δ t U μ)) : Estimate g w ρ t U μ β := by
  intro k s D r p B F L hs hD hr he hp hm hc ht hb hL hf
  have h := even_spread hw hr hρ hp hm hD he hc ht
  exact marked_price hU hp hm hr (h.sparse hw (H_symm ..) hl) hs hb hL hf

theorem physical {K ν : ℝ} (h : Small K ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      10^24 ≤ ν*(β*scale t U) → ∀ l : ℕ, 4*(4*(4*cell K ν)) ≤ side l →
      Estimate (plane l) (4*(4*cell K ν)) (target K ν) t U (chem 2 t U ν) β ∧
      Estimate (cube l) (4*(4*cell K ν)) ν t U (chem 3 t U ν) β := by
  let _ := h.ne
  obtain ⟨ε,he,h₂,h₃⟩ := Swarm.physical h
  refine ⟨ε,he,?_⟩
  intro t U β ht hu hl hb l hn
  have hm := one_le_logCell h.hk h.pos h.one
  have hρ : 0 ≤ target K ν := mul_nonneg h.pos.le (zero_le_one.trans hm)
  exact ⟨estimate hn hu.le hρ (h₂ t U β ht hu hl hb l hn),
    estimate hn hu.le h.pos.le (h₃ t U β ht hu hl hb l hn)⟩

end AH.Supply
