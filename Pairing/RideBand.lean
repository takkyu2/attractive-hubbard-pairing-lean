module

public import Pairing.RidePositions

/-! # Restricting a path to a consecutive family of complete bins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

open Heat.Motion Heat.Motion.Passage
variable {J ι V : Type} {e : J ↪ X} [Fintype ι] [Fintype B] [Fintype V]
    {a : Scripts ι B I} {w : Windows D a} {x : ι → X} {j : ι}
    {u v v' : Fin (side n)} {d₁ : V → B} {z : Word B I} {r : Slots D z}
    {y : X}
local notation "𝗗" => (D ∘ d₁)
local notation "𝗘" => (z ∘ d₁)
local notation "𝗙" => (Passage.location D δ y z r)
local notation "𝗚" => (orderAt D z r)
local notation "𝗜" => (Passage.location 𝗗 δ)
local notation "𝗞" => (Ribbon S D L)

structure CutBand (D : B → Bin n) (d₁ : V → B) (v v' : Fin (side n)) : Prop where
  inj : Function.Injective d₁
  first : ∀ i, v.val ≤ (D (d₁ i)).first
  last : ∀ i, (D (d₁ i)).stop ≤ v'.val
  other : ∀ b, (D b).stop ≤ v.val ∨ v'.val ≤ (D b).first ∨ b ∈ Set.range d₁

def subslots (d₁ : V → B) (r : Slots D z) : Slots (D ∘ d₁) (z ∘ d₁) :=
  fun l => r ⟨d₁ l.val,l.property⟩

local notation "𝗛" => (subslots d₁ r)
local notation "𝗝" => (CutBand D d₁ v v')
local notation "𝗟" => (orderAt 𝗗 𝗘 𝗛)

omit [Fintype I] [Fintype V] [Fintype B] in
theorem subslots_order (i : V) : 𝗟 i = 𝗚 (d₁ i) := by
  unfold orderAt
  change ((D (d₁ i)).stage (if h : z (d₁ i) ≠ none then
    (r ⟨d₁ i,h⟩).val else 0)).val = _
  rfl

omit [Fintype I] [Fintype X] in
theorem CutBand.locate (a₀ : 𝗝) (h₁ : 𝗞) (h₂ : v ≤ u) (h₃ : u ≤ v') :
    𝗙 u = 𝗜 (𝗙 v) 𝗘 𝗛 u := by
  have hi (i) : v.val ≤ 𝗚 (d₁ i) := (a₀.first i).trans (rank_bounds h₁ _ r).1
  have hd : Disjoint (before 𝗚 v.val) ((before 𝗟 u.val).image d₁) := by
    apply disjoint_left.mpr
    intro b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (hi i).not_gt (mem_filter.mp hb).2
  have hu : before 𝗚 u.val = before 𝗚 v.val ∪ (before 𝗟 u.val).image d₁ := by
    ext b
    simp only [before,mem_filter,mem_univ,true_and,mem_union,mem_image,subslots_order]
    constructor
    · intro hb
      rcases a₀.other b with hl|hr|⟨i,rfl⟩
      · exact .inl ((rank_bounds h₁ _ r).2.trans_le hl)
      · exact (hb.not_ge ((Fin.le_def.mp h₃).trans (hr.trans (rank_bounds h₁ _ r).1))).elim
      exact .inr ⟨i,hb,rfl⟩
    rintro (hl|⟨_,hl,rfl⟩)
    · exact hl.trans_le (Fin.le_def.mp h₂)
    exact hl
  rw [Passage.location,Passage.location,Passage.location,hu,walked,sum_union hd,
    sum_image (Set.injOn_of_injective a₀.inj),← add_assoc]
  rfl

end AH.Census.Group
