module

public import Pairing.RideBand
public import Pairing.HeatView

/-! # Position, displacement and both cuts of the physical band -/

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
local notation "𝗛" => (subslots d₁ r)
local notation "𝗝" => (CutBand D d₁ v v')
local notation "𝗞" => (Ribbon S D L)
local notation "𝗟" => (orderAt 𝗗 𝗘 𝗛)

variable {V₁ V₂ V₃ : Type} {ω : Heat.Windows V V₁ V₂ V₃ B} {S₁ : Finset (Coord n)}
local notation "𝗢" => (Ribbon S₁ 𝗗 L)
local notation "𝗣" => (MidClock ω D u)
local notation "𝗤" => (MidClock ω.before D v)
local notation "𝗨" => (MidClock ω.afterView D v')
local notation "𝗪" => (beforeBin 𝗗 δ (𝗙 v) 𝗘)

omit [Fintype V] [Fintype B] in
theorem MidClock.front (h₁ : 𝗤) (h₂ : 𝗣) : CutBand D ω.first v u := by
  refine ⟨fun _ _ he => Sum.inl.inj (Sum.inl.inj (ω.injective he)),
    fun i => h₁.right (.inl i),h₂.left,?_⟩
  intro b
  obtain ⟨(i|i)|(i|i),rfl⟩ := ω.surjective b
  · exact .inr (.inr ⟨i,rfl⟩)
  · exact .inr (.inl (h₂.right i))
  · exact .inl (h₁.early i)
  exact .inr (.inl (h₂.late i))

omit [Fintype V] [Fintype B] in
theorem MidClock.rear (h₂ : 𝗣) (h₃ : 𝗨) : CutBand D ω.second u v' := by
  refine ⟨fun _ _ he => Sum.inr.inj (Sum.inl.inj (ω.injective he)),
    h₂.right,fun i => h₃.left (.inr i),?_⟩
  intro b
  obtain ⟨(i|i)|(i|i),rfl⟩ := ω.surjective b
  · exact .inl (h₂.left i)
  · exact .inr (.inr ⟨i,rfl⟩)
  · exact .inl (h₂.early i)
  exact .inr (.inl (h₃.late i))

omit [Fintype I] [Fintype X] in
theorem CutBand.end_at (hb : 𝗝) (ha : 𝗞) (hr : 𝗢) (hle : v ≤ v') :
    𝗙 v + Heat.dest δ 𝗘 = 𝗙 v' := by
  rw [hb.locate ha hle le_rfl]
  change _ = _ + walked δ (before 𝗟 v'.val) 𝗘
  have ht : before 𝗟 v'.val = univ := by
    ext i
    exact mem_filter.trans ⟨fun h => h.1,fun h => ⟨h,
      (rank_bounds hr i 𝗛).2.trans_le (hb.last i)⟩⟩
  rw [ht]
  rfl

omit [Fintype I] [Fintype X] in
theorem CutBand.origin (hb : 𝗝) (ha : 𝗞) (hr : 𝗢) (i : V) :
    beforeBin D δ y z (d₁ i) = 𝗪 i := by
  obtain ⟨t₁,he⟩ := marked_time ha (d₁ i) r
  have ht := rank_bounds ha (d₁ i) r
  rw [he] at ht
  have h := hb.locate (δ := δ) (y := y) (r := r) ha (u := (D (d₁ i)).stage t₁)
    (Fin.le_def.mpr ((hb.first i).trans ht.1))
    (Fin.le_def.mpr (ht.2.le.trans (hb.last i)))
  rw [← walked_before ha r,← walked_before hr 𝗛,subslots_order,he]
  exact h

end AH.Census.Group
