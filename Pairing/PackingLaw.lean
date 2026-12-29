module

public import Pairing.Packing
public import Pairing.BeaconLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Every fixed subcollection of any packing pays a product of costs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Wick Records Wire Wire.Many Fiber

variable {X I Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n k : ℕ}
  {a b : ℝ} {x : Ω → X} {d : Ω → Ω → ℕ}

variable [Fintype Ω]

def faults (δ : I → X) (t U μ β : ℝ) (i : I) (a b : ℝ) (S : Ω → Finset (Fin (side n)))
    (x : Ω → X) (d : Ω → Ω → ℕ) (R : Record X (side n)) :=
  univ.filter fun p : Ω × Ω => 2*budget b (span d p) ≤
    rect δ t U μ β i R a (S p.1) (S p.2) (x p.1) (x p.2)

local notation "Z₀" => Z δ t U μ β

set_option maxHeartbeats 800000 in
theorem packing_law (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 0 ≤ a)
    (x : Ω → X) (g : Geometry d) (hg : ∀ v, ∑ z, (1/2:ℝ)^d v z ≤ 256) :
    ∀ᶠ N in atTop, ∀ P : Finset (Ω × Ω), ∀ (n m : ℕ) (S : Ω → Finset (Fin (side n)))
      (E : Finset (Record X (side n))), N = side n → side n = m+m → Layout δ x d S a U β b →
      (∀ R ∈ E, ∃ C, Packing d (faults δ t U μ β i a b S x d R) C ∧ P ⊆ C) →
      (∑ R ∈ E, probMass δ t U μ β i R) ≤ 3 * Z₀ * ∏ p ∈ P, toll b (span d p) := by
  rw [eventually_all]
  intro P
  have hz := Z_pos δ t U μ β
  have hp : 0 < b := by linarith
  by_cases hP : P.Nonempty
  · let _ : Nonempty P := nonempty_coe_sort.mpr hP
    let e := (Fintype.equivFin P).symm
    let v := fun j => (e j).val.1
    let w := fun j => (e j).val.2
    have he : ∏ p ∈ P, toll b (span d p) = ∏ j, toll b (d (v j) (w j)) := by
      rw [← prod_attach P (fun p => toll b (span d p))]
      exact (Equiv.prod_comp e (fun p : P => toll b (span d p.val))).symm
    filter_upwards [crossing_law (k := Fintype.card P) i hs ht hU hμ hβ hb hc ha x d]
      with N hh n m S E hn hm hL hC
    rw [he]
    by_cases hE : E.Nonempty
    · obtain ⟨R,hR⟩ := hE
      obtain ⟨C,h₁,h₂⟩ := hC R hR
      have h₃ (j) := h₂ (e j).property
      have h₄ {j l} (hn : l ≠ j) : (e j).val ≠ (e l).val :=
        fun he' => hn (e.injective (Subtype.ext he')).symm
      refine hh v w n m S E hn hm hL ⟨?_,?_,fun j => hg (v j)⟩ ?_
      · intro j l h
        exact e.injective (Subtype.ext (h₁.ends g (h₃ j) (h₃ l) h))
      · exact fun j l h => h₁.distances g (h₃ j) (h₃ l) (h₄ h)
      intro T hT
      obtain ⟨D,g₁,g₂⟩ := hC T hT
      refine ⟨fun j => (mem_filter.mp (g₁.subset (g₂ (e j).property))).2,fun j l h => ?_⟩
      have h₅ := g₁.excludes g (g₂ (e j).property) (g₂ (e l).property) (h₄ h)
      apply le_trans (le_of_not_ge fun hh' => h₅ (mem_filter.mpr ⟨mem_univ _,hh'⟩))
      exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (budget_pos hp _).le
    rw [not_nonempty_iff_eq_empty.mp hE,sum_empty]
    unfold toll; positivity
  rw [not_nonempty_iff_eq_empty.mp hP]
  filter_upwards [probe_total δ t μ i hU hβ] with N hh n m S E hn hm hL hC
  subst N
  rw [prod_empty,mul_one]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun _ _ _ => prob_nn ..)).trans (hh.trans (by linarith only [hz]))

end AH.Sweep.Beacon
