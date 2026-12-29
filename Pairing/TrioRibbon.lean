module

public import Pairing.Trio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A straight partition of the entire recording window -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

theorem slot_in (x : Slot p) : (F.bins x).indices ⊆ 𝓢₇ := by
  intro q
  obtain ⟨v,rfl⟩ := (Wire.zIndex n).surjective q
  rw [F.mem,F.mem_full]
  intro h
  exact ⟨(Nat.le_add_right _ _).trans ((F.contained x).1.trans h.1),
    h.2.trans_le ((F.contained x).2.trans (F.limit _))⟩

theorem order (he : x.1 < y.1) : F.base x+F.extent x.2 ≤ F.base y :=
  (F.contained x).2.trans ((F.earlier he).trans (F.contained y).1)

theorem unique (h : Wire.zIndex n u ∈ (F.bins x).indices)
    (g : Wire.zIndex n u ∈ (F.bins y).indices) : x = y := by
  rw [F.mem] at h g
  rcases lt_trichotomy x.1 y.1 with he|he|he
  · exact False.elim ((h.2.trans_le ((F.order he).trans g.1)).false)
  · rcases x with ⟨a,b⟩
    rcases y with ⟨a',b'⟩
    change a = a' at he
    subst a'
    rcases b with _|⟨_|_⟩ <;> rcases b' with _|⟨_|_⟩ <;> try rfl
    all_goals simp only [base,extent,shift] at h g; omega
  exact False.elim ((g.2.trans_le ((F.order he).trans h.1)).false)

theorem layout : Layout 𝓢₇ 𝓓₇ := by
  refine ⟨F.slot_in,fun i j h => disjoint_left.mpr ?_⟩
  intro q
  obtain ⟨v,rfl⟩ := (Wire.zIndex n).surjective q
  exact fun hi hj => h (F.unique hi hj)

theorem partition : fills 𝓢₇ 𝓓₇ := by
  refine ⟨F.layout,eq_of_subset_of_card_le (biUnion_subset.mpr fun i _ => F.slot_in i) ?_⟩
  rw [card_biUnion (fun i _ j _ h => F.layout.dis i j h),Bin.size]
  change p*F.period ≤ ∑ i : Fin p × Option Bool, (F.bins i).indices.card
  simp only [Bin.size,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  change p*F.period ≤ ∑ _ : Fin p, (2*F.core + (2*F.edge+2*F.edge))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by unfold period; ring)

theorem ribbon (hl : 0 < L) (he : L ≤ F.edge) : Ribbon 𝓢₇ 𝓓₇ L := by
  refine ⟨F.partition,fun _ => linear_straight _,?_,fun x =>
    (Nat.mul_le_mul_left 2 he).trans (F.length_bound x).1,hl⟩
  intro u v z hu hv hz hz'
  exact (F.mem_full _).mpr ⟨((F.mem_full _).mp hu).1.trans hz.le,
    lt_trans hz' ((F.mem_full _).mp hv).2⟩

end AH.Census.Group.Trio
