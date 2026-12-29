module

public import Pairing.FibreRisk
public import Pairing.PlateVolume

/-! # A missing available candidate either was missing initially or was read by the interaction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Deck
variable (M : Deck u v p η)

def poorly (H : ℝ) (r : M.Perm) :=
  univ.filter fun c => supply M.G M.d (shut _) r c < H

def hit (r : M.Perm) (T : M.I → Prop) :=
  univ.filter fun c => ∃ i, Label.near M.G M.d (shut _) r i c ∧ T i

theorem mem_hit {r : M.Perm} {T : M.I → Prop} {c : C} :
    c ∈ M.hit r T ↔ ∃ i, Label.near M.G M.d (shut _) r i c ∧ T i := by
  simp only [hit,mem_filter,mem_univ,true_and]

def clash (r : M.Perm) (x : M.Index) :=
  M.hit r (fun i => M.g.pinned i x.1 ∨
    (¬M.hidden x.1 x.2.1 i ∧ x.2.2 i ≠ none))

def stamp (r : M.Perm) (z : M.Flags) := M.hit r (Roll.frozen M.o M.dist z)

theorem no_spurious (r : M.Perm) (t : M.Table) (z : M.Flags) :
    M.clash r (M.idx (line r (shut _)) t z) =
      M.hit r (fun i => M.g.pinned i t) := by
  unfold clash idx
  congr 1
  funext i
  exact propext ⟨fun h => h.elim id fun h => False.elim (h.2 (ite_eq_right h.1)), Or.inl⟩

theorem lost {H : ℝ} (r : M.Perm) (x : M.Index) {c : C}
    (hc : supply (M.offer x) M.d (shut _) r c < H) :
    c ∈ M.poorly H r ∪ M.clash r x ∪ M.stamp r x.2.1 := by
  by_contra hn
  simp only [mem_union,not_or] at hn
  apply hn.1.1 (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ hc⟩)
  refine sum_le_sum fun i _ => bit_mono fun hi => ?_
  have hd : ¬ (M.g.pinned i x.1 ∨ (¬M.hidden x.1 x.2.1 i ∧ x.2.2 i ≠ none)) :=
    fun he => hn.1.2 (M.mem_hit.mpr ⟨i,hi,he⟩)
  have ht : ¬ Roll.frozen M.o M.dist x.2.1 i :=
    fun he => hn.2 (M.mem_hit.mpr ⟨i,hi,he⟩)
  have hh : ¬M.hidden x.1 x.2.1 i := fun h => h.elim (fun h => hd (.inl h)) ht
  exact ⟨hi.1,⟨⟨hh,Classical.byContradiction fun h => hd (.inr ⟨hh,h⟩)⟩,hi.2.1⟩,hi.2.2⟩

end Deck
end AH.Fibre
