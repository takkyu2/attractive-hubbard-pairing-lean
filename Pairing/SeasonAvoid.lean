module

public import Pairing.SeasonStreets
public import Pairing.Translation
public import Pairing.EditionLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translate the two prescribed lattice points away from the first shear -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}
variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X} {x y : X}

omit [Fintype X] [Fintype I] in
theorem adjacent_shift (z : X) (h : Photo.adjacent δ (z+x) (z+y)) :
    Photo.adjacent δ x y := by
  rcases h with he|⟨⟨⟨a,b⟩,p⟩,hx,hy⟩
  · exact .inl (add_left_cancel he)
  refine .inr ⟨((a-z,b),p),?_,?_⟩
  · cases p <;> simp only [AH.src,ite_true,Bool.false_eq_true,ite_false] at hx ⊢
    · apply add_left_cancel (a := z)
      rw [hx,add_sub_cancel]
    apply add_left_cancel (a := z)
    rw [hx,← add_assoc,add_sub_cancel]
  cases p <;> simp only [AH.dst,ite_true,Bool.false_eq_true,ite_false] at hy ⊢
  · apply add_left_cancel (a := z)
    rw [hy,← add_assoc,add_sub_cancel]
  apply add_left_cancel (a := z)
  rw [hy,add_sub_cancel]

theorem avoid (hh : 2 < Fintype.card X) (h : ¬Photo.adjacent δ x y) :
    ∃ p : Bool → X, (∀ b, firstSite δ ≠ p b) ∧
      (∀ b, ¬Photo.adjacent δ (p (!b)) (p b)) ∧ p true - p false = y-x ∧
      ∀ t U μ β, G δ t U μ β (p false) (p true) = G δ t U μ β x y := by
  let s : Finset X := {firstSite δ - x,firstSite δ - y}
  have hc : s.card ≤ 2 := by
    unfold s
    exact le_trans (card_insert_le ..) (by simp)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ s := by
    by_contra! hn
    exact (hc.trans_lt hh).ne (by rw [eq_univ_of_forall hn,card_univ])
  have hx : firstSite δ ≠ z+x := fun he =>
    hz (mem_insert.mpr (.inl (eq_sub_iff_add_eq.mpr he.symm)))
  have hy : firstSite δ ≠ z+y := fun he =>
    hz (mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_iff_add_eq.mpr he.symm))))
  refine ⟨fun b => if b then z+y else z+x,?_,?_,add_sub_add_left_eq_sub ..,fun _ _ _ _ =>
    G_shift _ _ _ _ _ _ _ _⟩
  · intro b
    cases b
    · exact hx
    exact hy
  intro b
  cases b
  · intro ha
    apply h
    exact (adjacent_shift z (x := y) (y := x) ha).imp Eq.symm Photo.reverse
  exact fun ha => h (adjacent_shift z ha)

omit [Fintype I] in
theorem room_for_two (i : I) {l : ℕ} (g : Spectral.Grid δ (AH.side l)) :
    2 < Fintype.card X := by
  have hh : Injective (fun z : AH.Coord l => g.lay (fun _ => z)) := fun a b he =>
    congrFun (g.lay.injective he) i
  have he := Fintype.card_le_of_injective _ hh
  rw [ZMod.card] at he
  exact lt_of_lt_of_le (by unfold AH.side; omega) he

end AH.Mosaic.Atlas
