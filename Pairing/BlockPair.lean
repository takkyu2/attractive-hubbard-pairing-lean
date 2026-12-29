module

public import Pairing.BlockFamily

/-! # Product indexing of discrete integrals with finitely many rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tensor
open Function QXY.Ray


variable {I E Ω : Type} [Fintype E] {p : E → Ω → ℝ}
  {f g : (E → Ω) → ℝ} {S T : Finset E} {a b : ℝ}

omit [Fintype E] in
theorem rows (s : Finset I) (f : I × Ω → ℝ) (r : I → ℝ)
    (ho : ∀ i ∉ s, ∀ x, f (i,x) = 0)
    (h : ∀ i ∈ s, HasSum (fun x => f (i,x)) (r i)) :
    HasSum f (∑ i ∈ s, r i) := by
  let g (i : I) (w : I × Ω) := if w.1 = i then f w else 0
  have hg (i : I) (hi : i ∈ s) : HasSum (g i) (r i) := by
    have he : Injective (Prod.mk i : Ω → I × Ω) := fun _ _ h' => congrArg Prod.snd h'
    refine (he.hasSum_iff ?_).mp ((h i hi).congr_fun fun x => ?_)
    · rintro ⟨j,x⟩ hx
      exact ite_eq_right fun h' => hx ⟨x,Prod.ext h'.symm rfl⟩
    exact ite_eq_left rfl
  refine (family s g r hg).congr_fun ?_
  rintro ⟨i,x⟩
  by_cases hi : i ∈ s
  · simp [g,hi]
  simp [g,ho _ hi x]

omit [Fintype E] in
theorem move {f : Ω → ℝ} {g : I → ℝ} (k : Ω → I)
    (h : Set.InjOn k (support f)) (hh : support g ⊆ k '' (support f))
    (he : ∀ x, f x ≠ 0 → g (k x) = f x) :
    HasSum f a ↔ HasSum g a := by
  symm
  refine hasSum_iff_hasSum_of_ne_zero_bij (fun x : support f => k x) ?_ ?_
    (fun x => he x x.property)
  · exact fun x y h' => Subtype.ext (h x.property y.property h')
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hh hx
  exact ⟨⟨z,hz⟩,rfl⟩

end AH.Tensor
