module

public import Pairing.CubeLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Charging common queries to visits and shared components only -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

theorem contacts.in_component (h : contacts U B x) (hx : x ∈ U) :
    meets (component U x) B :=
  h.elim (fun hb => ⟨x,self_mem hx,hb⟩) And.right

theorem contacts.joint (h : contacts U B x) (h' : contacts U C x) (hx : x ∈ U) :
    x ∈ shared U ∅ B C :=
  touched.mpr ⟨_,island hx,by simp,h.in_component hx,h'.in_component hx,self_mem hx⟩

theorem contacts.either (h : contacts U B x) (h' : contacts U C x) :
    x ∈ shared U ∅ B C ∪ (B ∩ C) := by
  by_cases he : x ∈ U
  · exact mem_union_left _ (h.joint h' he)
  exact mem_union_right _ (mem_inter.mpr ⟨h.resolve_right (fun hh => he hh.1),
    h'.resolve_right (fun hh => he hh.1)⟩)

def degree (u : E → Cell n) (d : ℕ) :=
  ∀ S : Finset E, S.card ≤ d * (S.image u).card

structure Screen (M L : Map n u v a b) (W : Finset E) (U : Finset (Cell n)) : Prop where
  first : Contains M W U
  second : Contains L W U
  high : ∀ e ∈ W, u e ∈ U

local notation "F" => shared U ∅ (projected M) (projected L)


omit [Fintype E] in
theorem Screen.size (h : Screen M L W U) (hm : Slope M) (hl : Slope L)
    (hd : degree u d) :
    (keys M L W).card ≤ d*(F).card ∧
    (both M L W).card ≤ d*((F).card + (projected M ∩ projected L).card) := by
  constructor
  · apply (hd _).trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    refine image_subset_iff.mpr ?_
    intro e he
    obtain ⟨he,hw⟩ := mem_inter.mp he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    exact (on_road hm h.first h₁).joint (on_road hl h.second h₂) (h.high e hw)
  apply (hd _).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  refine image_subset_iff.mpr ?_
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  exact (on_road hm h.first h₁).either (on_road hl h.second h₂)

theorem common_cost (B C : Finset (Cell n)) : ((B ∩ C).card:ℝ) ≤ closeSum B C := by
  have he : ((B ∩ C).card:ℝ) = ∑ _x ∈ B ∩ C, (1:ℝ) := by simp
  rw [he]
  refine le_trans (sum_le_sum (g := fun x => nearby x C) ?_)
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => nearby_nn ..))
  intro x hx
  have hh := single_le_sum (f := fun y => fade (gap x y)) (fun _ _ => (fade_pos _).le)
    (mem_inter.mp hx).2
  simpa only [nearby,self,fade,Nat.zero_div,pow_zero] using hh

end AH.Cubic
