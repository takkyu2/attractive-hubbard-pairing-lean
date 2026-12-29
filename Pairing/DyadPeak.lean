module

public import Pairing.DyadTensor

/-! # Maximum centered displacement over all observed cuts inside a set of bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

def sectionCuts (𝒮 : Finset (Finset B)) (D : Finset B) := 𝒮.image (· ∩ D)

omit [Fintype B] in
theorem section_ordered (hc : Ordered 𝒮) (D : Finset B) : Ordered (sectionCuts 𝒮 D) := by
  intro a ha b hb
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ha
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hb
  exact (hc S hS T hT).imp (fun h => inter_subset_inter h (Subset.refl _))
    (fun h => inter_subset_inter h (Subset.refl _))

def readings (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ) (D : Finset B) (w : Word B I) :=
  insert (0:ℝ) ((𝒮 ×ˢ univ).image fun j : Finset B × I => |dev p u (j.1 ∩ D) w j.2|)

def peak (𝒮 : Finset (Finset B)) (p : I → ℝ) (u : B → ℝ) (D : Finset B) (w : Word B I) :=
  (readings 𝒮 p u D w).max' (insert_nonempty ..)

variable {D : Finset B}

omit [Fintype B]

theorem peak_nn : 0 ≤ peak 𝒮 p u D w := le_max' _ _ (mem_insert_self ..)

theorem peak_bound (h : S ∈ 𝒮) (i : I) : |dev p u (S ∩ D) w i| ≤ peak 𝒮 p u D w :=
  le_max' (readings 𝒮 p u D w) _ (mem_insert_of_mem (mem_image.mpr
    ⟨(S,i),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩))

theorem peak_leaves (h : 0 < R) (h' : R ≤ peak 𝒮 p u D w) :
    leaves (sectionCuts 𝒮 D) p u R w := by
  have hh : peak 𝒮 p u D w ∈ readings 𝒮 p u D w := max'_mem ..
  rcases mem_insert.mp hh with e|e
  · exact (h.not_ge (h'.trans_eq e)).elim
  obtain ⟨⟨S,i⟩,hs,he⟩ := mem_image.mp e
  exact ⟨_,mem_image.mpr ⟨S,(mem_product.mp hs).1,rfl⟩,i,h'.trans_eq he.symm⟩

theorem peak_agree {v : B → ℝ} (ht : ∀ b ∈ D, u b = v b)
    (hw : ∀ b ∈ D, w b = w' b) : peak 𝒮 p u D w = peak 𝒮 p v D w' := by
  have h (S : Finset B) (i : I) : dev p u (S ∩ D) w i = dev p v (S ∩ D) w' i := by
    have h₁ : lifted (S ∩ D) w i = lifted (S ∩ D) w' i :=
      sum_congr rfl fun b hb => by rw [hw b (mem_inter.mp hb).2]
    have h₂ : elapsed u (S ∩ D) = elapsed v (S ∩ D) :=
      sum_congr rfl fun b hb => ht b (mem_inter.mp hb).2
    rw [dev,dev,h₁,h₂]
  simp only [peak,readings,h]

end AH.Census.Group.Heat.Motion
