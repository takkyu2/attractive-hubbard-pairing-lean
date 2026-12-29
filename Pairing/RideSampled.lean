module

public import Pairing.RideHalves

/-! # A single physical row realizes each coarse observation for every path -/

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
local notation "𝗝" => (CutBand D d₁ v v')
local notation "𝗞" => (Ribbon S D L)

variable {V₁ V₂ V₃ : Type} {ω : Heat.Windows V V₁ V₂ V₃ B} {S₁ : Finset (Coord n)}
local notation "𝗢" => (Ribbon S₁ 𝗗 L)

local notation "𝗫" => (fun i => Bin.first (D (d₁ i)))

theorem next_bin (d : B → ℕ) (k : ℕ) :
    before d k = univ ∨ ∃ b, before d k = before d (d b) := by
  let E := univ.filter fun i => k ≤ d i
  by_cases he : E.Nonempty
  · obtain ⟨b,hb,h⟩ := exists_min_image E d he
    right
    refine ⟨b,Subset.antisymm (before_le d (mem_filter.mp hb).2) ?_⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hn =>
      (mem_filter.mp hi).2.not_ge (h i (mem_filter.mpr ⟨mem_univ _,hn⟩))⟩
  left
  ext i
  exact mem_filter.trans ⟨And.left,fun h => ⟨h,lt_of_not_ge fun hn =>
    he ⟨i,mem_filter.mpr ⟨h,hn⟩⟩⟩⟩

omit [Fintype I] [Fintype X] in
theorem CutBand.sample (hc : 𝗝) (ha : 𝗞) (hr : 𝗢) (hv : v ≤ v') (k : ℕ) :
    ∃ u, v ≤ u ∧ u ≤ v' ∧ ∀ (y : X) (z : Word B I) (r : Slots D z),
      site δ 𝗫 (Passage.location D δ y z r v) (z ∘ d₁) k =
      Passage.location D δ y z r u := by
  rcases next_bin 𝗫 k with hk|⟨b,hk⟩
  · refine ⟨v',hv,le_rfl,fun y z r => ?_⟩
    rw [site,hk]
    exact hc.end_at ha hr hv
  have hl : 0 < (D (d₁ b)).len := by have := ha.long (d₁ b); have := ha.pos; omega
  have hs : (D (d₁ b)).first < (D (d₁ b)).stop := by unfold Bin.stop; omega
  let u₀ : Fin (side n) := ⟨(D (d₁ b)).first,(hs.trans_le (hc.last b)).trans v'.isLt⟩
  refine ⟨u₀,Fin.le_def.mpr (hc.first b),Fin.le_def.mpr ((hs.trans_le (hc.last b)).le),
    fun y z r => ?_⟩
  rw [site,hk]
  have he := hc.locate (y := y) (r := r) (δ := δ) ha (u := u₀)
    (Fin.le_def.mpr (hc.first b)) (Fin.le_def.mpr ((hs.trans_le (hc.last b)).le))
  have hn : ¬orderAt (D ∘ d₁) (z ∘ d₁) (subslots d₁ r) b < u₀.val :=
    (rank_bounds hr b (subslots d₁ r)).1.not_gt
  rw [spot (u₀ := u₀) (b := b) hr (subslots d₁ r) le_rfl (show u₀.val < ((D ∘ d₁) b).stop from hs),ite_eq_right hn] at he
  rw [he,← as_bin]
  rfl

end AH.Census.Group
