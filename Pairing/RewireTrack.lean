module

public import Pairing.RewireSum
public import Pairing.CutTrack

/-! # Support and size of the edited panel, including all cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {T' : Record X N} {κ : Type} {s d : κ → Strip X I N} {V : Finset σ}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "C" => Rewire.blocks A ℛ₂ V s d
local notation "j₀" => Rewire.index (κ := κ) A ℛ₂ V

variable {L : ℕ}

omit [AddCommGroup X] in
theorem sameClock.foot_eq (g : sameClock T T') (a : Placed (Depth N (width X I)) X) :
    foot I T a = foot I T' a := by
  ext ⟨u,z⟩
  simp only [foot_leg,g.same_track]

omit [AddCommGroup X] in
theorem leg_le {a : Strip X I N} {p : Bool}
    (ha : carried A a) (hl : ∀ i, (foot I T (A i)).card ≤ L) :
    (foot I T (.quiet a p)).card ≤ L := by
  obtain ⟨i,hi⟩ := ha
  refine (card_le_card ?_).trans (hl i)
  rintro ⟨u,x⟩ hv
  exact (foot_leg _ _ _).mpr ⟨_,hi,mem_foot_quiet.mp hv⟩

variable (g : Rewire A (finePins I T') V s d)

theorem cut_size (hl : ∀ i, (foot I T (A i)).card ≤ 4*L)
    (hv : ∀ i, (track T (s i)).card + (track T (d i)).card ≤ 4*L)
    (he : sameClock T T') :
    ∀ i, (foot I T' (C i)).card ≤ 4*L := by
  rintro (x|i|i) <;> rw [← he.foot_eq]
  · exact leg_le (p := x.val.2) x.property.1 hl
  · exact hl i.val
  simp only [Rewire.blocks,move_foot,quiet_foot]
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (hv i))

include g in
theorem cut_vacant {f h : κ → Point X I N}
    (hs : ∀ i, ∃ k, (s i).pos k = f i)
    (hd : ∀ i, ∃ k, (d i).pos k = h i)
    (hgap : ∀ i, Disjoint (track T' (s i)) (track T' (d i))) :
    Vacancies C Λ₂ j₀ f h := by
  refine ⟨Rewire.index_inj,fun i => ⟨?_⟩⟩
  exact ⟨s i,d i,rfl,hs i,hd i,no_link (g.cuts i).1 (g.cuts i).2 (hgap i)⟩

theorem cut_regular {r : ℝ} (he : sameClock T T')
    (hr : ∀ i, Piece.regular r (pieces Λ A i)) :
    ∀ i ∉ Set.range j₀, Piece.regular r (pieces Λ₂ C i) := by
  rw [← he.same_lines δ t U μ β]
  exact Rewire.regular (V := V) (R' := ℛ₂) (s := s) (d := d) hr

include g

theorem cut_count [Fintype σ] [Fintype κ] (he : sameClock T T')
    {K : ℕ} (hk : (univ.filter fun i => (pieces Λ A i).charged).card ≤ K) :
    (univ.filter fun i => (pieces Λ₂ C i).charged).card ≤ K + Fintype.card κ := by
  rw [← he.same_lines δ t U μ β]
  exact g.charged_le.trans (Nat.add_le_add_right hk _)

theorem cut_price [Fintype σ] [Fintype κ] (he : sameClock T T') :
    ∑ i, Real.log (pieces Λ A i).volume -
      ∑ z ∈ univ.filter (fun z => z ∉ Set.range j₀), Real.log (pieces Λ₂ C z).volume =
      ∑ i ∈ (univ.filter fun i => (pieces Λ A i).charged) \ V,
        Real.log (pieces Λ A i).volume := by
  rw [← he.same_lines δ t U μ β]
  exact g.price

end AH.Sweep.Panel
