module

public import Pairing.TollEdge
public import Pairing.TollBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact addition formula for a range-limited interaction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Tolls
variable (D : Tolls I Y X) {f : I → X} {a b : Pick Y} {x y : X}
local notation "ℓ" => line r w
variable [Fintype I] [Fintype Y]
local notation "G₀" => D.graph

def short :=
  ∀ i j, D.reach < D.range i j → ∀ a b, compatible a b → ∀ x y,
    D.W i a x ≠ 0 → D.W j b y ≠ 0 → D.clear i j x y ∧ D.cost i j x y = 0

theorem pair_on (hd : D.short) (hw : singly w) (hf : Background.inside G₀ D.W ℓ f S)
    (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) : D.clear i j (f i) (f j) := by
  have ha := assigned r hw hn
  rcases lt_or_ge D.reach (D.range i j) with hh|hh
  · exact (hd i j hh _ _ ha _ _ (hf.1 i hi) (hf.1 j hj)).1
  obtain ⟨e,he⟩ := D.serve hh hn
  have hv : (G₀).value ℓ f e ≠ 0 := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hf.2 e hi hj
    exact hf.2 e hj hi
  rw [D.fee_eq he,fee,ite_eq_left ⟨ha,hf.1 i hi,hf.1 j hj⟩] at hv
  exact of_not_not fun hc => hv (ite_eq_right hc)

theorem allowed (hw : singly w) (hf : ∀ j ∈ S, D.W j (ℓ j) (f j) ≠ 0)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.clear i j (f i) (f j)) :
    Background.inside G₀ D.W ℓ f S := by
  refine ⟨hf,fun e hi hj => ?_⟩
  have hn := (G₀).distinct e
  rw [D.fee_eq (i := (G₀).left e) (j := (G₀).right e) (.inl ⟨rfl,rfl⟩ : D.serves _ _ e),
    fee,ite_eq_left ⟨assigned r hw hn,hf _ hi,hf _ hj⟩,ite_eq_left (hc _ hi _ hj hn)]
  exact (Real.exp_pos _).ne'

theorem joined_sum (hi : i ∉ S) (l : I → Pick Y) (f : I → X) :
    ∑ e ∈ Socket.joined G₀ i S, Real.log ((G₀).value l f e) =
      ∑ j ∈ S.filter (fun j => D.range i j ≤ D.reach), Real.log (D.fee i j (l i) (l j) (f i) (f j)) := by
  refine sum_bij (fun e _ => D.partner i e) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hh,hm⟩ := D.served he
    exact mem_filter.mpr ⟨hm,D.near hh⟩
  · intro e he e' he' hh
    apply D.single (D.served he).1
    rw [hh]
    exact (D.served he').1
  · intro j hj
    obtain ⟨hm,hr⟩ := mem_filter.mp hj
    obtain ⟨e,he⟩ := D.serve hr (fun h => hi (h.symm ▸ hm))
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,D.identify he⟩
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨rfl,hm⟩
    exact .inr ⟨rfl,hm⟩
  exact fun e he => congrArg Real.log (D.fee_eq (D.served he).1 l f)

end Tolls
end AH.Fibre.Lane
