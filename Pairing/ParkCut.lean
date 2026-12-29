module

public import Pairing.ParkRoute

/-! # A separated component is reconstructed using only the requests based inside it -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

theorem stable.inside (h : stable (seat z A) P) (hz : z ∈ P) :
    seat z (A ∩ P) = seat z A ∩ P := by
  have hm := seat_mono z (inter_subset_left (s₁ := A) (s₂ := P))
  ext y
  constructor
  · intro hy
    refine mem_inter.mpr ⟨hm hy,?_⟩
    by_cases hh : y ∈ A ∩ P
    · exact (mem_inter.mp hh).2
    exact ((h.down hm).added hy hh).mp hz
  intro hy
  obtain ⟨he,hp⟩ := mem_inter.mp hy
  by_cases ha : y ∈ A
  · exact grow _ _ (mem_inter.mpr ⟨ha,hp⟩)
  have he' := (seat_mem.mp he).resolve_left ha
  refine seat_mem.mpr (.inr fun x hx => ?_)
  by_contra! hl
  have hm' : ∀ b, order z b < order z y → b ∈ A :=
    fun b hb => Classical.byContradiction fun hn => hb.not_ge (he' _ hn)
  exact hx (mem_inter.mpr ⟨hm' x hl,(h.path (grow _ _ (hm' x hl))
    (fun b hb => grow _ _ (hm' b ((earlier hb).trans hl)))).mp hz⟩)

theorem stable.outside (h : stable (seat z A) P) (hz : z ∉ P) :
    seat z A ∩ P = A ∩ P := by
  refine Subset.antisymm ?_ (inter_subset_inter (grow ..) Subset.rfl)
  intro x hx
  obtain ⟨ha,hp⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨Classical.byContradiction fun hn => hz ((h.added ha hn).mpr hp),hp⟩

theorem stable.sublist (h : stable (fill l) P) :
    fill (l.filter fun z => decide (z ∈ P)) = fill l ∩ P := by
  induction l with
  | nil => simp [fill]
  | cons z l ih =>
    rw [fill] at h ⊢
    have ht := ih (h.down (grow ..))
    by_cases hz : z ∈ P
    · simp only [List.filter_cons,hz,decide_true,ite_true,fill,ht]
      exact h.inside hz
    simp only [List.filter_cons,hz,decide_false,Bool.false_eq_true,ite_false,ht]
    exact (h.outside hz).symm

end AH.Park
