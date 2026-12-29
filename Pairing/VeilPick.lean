module

public import Pairing.VeilLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose a largest remaining witness, then remove all intersecting balls -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

structure Measure (d : C → C → ℕ) : Prop where
  self : ∀ c, d c c = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable (h : Measure d)
include h

theorem other (he : separate d s t) : separate d t s := by
  rwa [separate,h.symm,add_comm]

theorem pick (S : Finset (Spot C)) :
    ∃ T ⊆ S, pack d T ∧ ∀ s ∈ S, ∃ t ∈ T, d s.2 t.2 ≤ 2*rad t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨∅,Subset.rfl,by simp [pack],by simp⟩
    obtain ⟨t,ht,hm⟩ := S.exists_max_image rad hn
    let U := S.filter (separate d t)
    have hu : U ⊂ S := ⟨filter_subset ..,fun he => by
      have hp := (mem_filter.mp (he ht)).2
      simp [separate,h.self] at hp⟩
    obtain ⟨T,hT,hp,hq⟩ := ih U hu
    refine ⟨insert t T,insert_subset ht (hT.trans hu.1),?_,?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
      · exact False.elim (hxy rfl)
      · exact (mem_filter.mp (hT hy')).2
      · exact other h (mem_filter.mp (hT hx')).2
      exact hp _ hx' _ hy' hxy
    intro s hs
    by_cases he : separate d t s
    · obtain ⟨x,hx,hl⟩ := hq s (mem_filter.mpr ⟨hs,he⟩)
      exact ⟨x,mem_insert_of_mem hx,hl⟩
    refine ⟨t,mem_insert_self ..,?_⟩
    rw [h.symm]
    have := hm _ hs
    unfold separate at he
    omega

end AH.Veil
