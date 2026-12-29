module

public import Pairing.TimeGate
public import Pairing.RideStation
public import Pairing.WalkMean

/-! # No visits or marks beyond the bins between the two cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒜" => display e I F c S D T L

variable [Fintype B] {A : Finset B} {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

open Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon
variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable [Nonempty J] {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}
local notation "Q₁" => replay e δ D x s

variable {R₀ : ℝ} {V : Finset X} {o : Program ι I D}

omit [Nonempty J] [Fintype J] [Fintype I] [Fintype B] [Fintype X] [AddCommGroup X] in
theorem used_index {σ : Type} {v : ∀ i, Fin (m i+2) → σ} {y : σ}
    (h : y ∈ Paths.used v) : ∃ i j, v i j = y := by
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  exact ⟨i,j,he⟩

def coversTime (D : B → Bin n) (A : Finset B) (a₁ a₂ : Fin (side n)) :=
  ∀ b q, a₁ ≤ q → q ≤ a₂ → Wire.zIndex n q ∈ (D b).indices → b ∈ A

variable (g : Scan e δ F c S D T K L h)
  (r : Ribbon S D L) (rL : Station e F c S D T L α₁ a₁) (rR : Station e F c S D T L α₂ a₂)
  (p₁ : Paths (display e I F c S D T L) (pinSlot X I a₁) m v)
  (hw₁ : ∀ j, (display e I F c S D T L (Paths.finish v j)).enters.1 ≤ pinSlot X I a₂ ∧
    pinSlot X I a₂ < (display e I F c S D T L (Paths.finish v j)).leaves.1)
  (cov : coversTime D A a₁ a₂)
include p₁ hw₁ cov
omit [Fintype J]

include g r rL rR in
omit [Nonempty J] in
theorem visitedBy_range (h₀ : a₁ ≤ a₂) (b : B) (hb : b ∉ A) : visitedBy E₁ b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨j,hj,d,he,_,q,hq,hb'⟩ := (mem_filter.mp hx).2
  have ha : availableBlock e F c S D T L (𝒜 j) := j.property
  rw [he] at ha
  obtain ⟨j,l,rfl⟩ := used_index hj
  change 𝒜 (v j l) = .quiet d true at he
  obtain ⟨_,_,w,hl,hr⟩ := mem_filter.mp hq
  apply hb
  rcases le_or_gt a₁ q with h|h
  · rcases le_or_gt q a₂ with h'|h'
    · exact cov _ _ h h' hb'
    have hu := ((p₁.rising j).monotone (Fin.le_last l)).trans (hw₁ j).1
    change (𝒜 (v j l)).enters.1 ≤ w₁ at hu
    rw [he] at hu
    have hu' := (show w₁ < gateSlot q w from stamp_lt.mpr (Or.inl h')).trans hr
    have hz := (rR.brief g (r.straight _) ha.1 ha.2 hu hu').1 q hq
    have hh : b = α₂ := of_not_not fun hn => disjoint_left.mp (g.layout.dis _ _ hn) hb' hz
    exact hh.symm ▸ cov _ _ h₀ le_rfl rR.site
  have hu := p₁.after j l
  rw [he] at hu
  have hu' := hl.trans (show gateSlot q w < u₁ from stamp_lt.mpr (Or.inl h))
  have hz := (rL.brief g (r.straight _) ha.1 ha.2 hu'.le hu).1 q hq
  have hh : b = α₁ := of_not_not fun hn => disjoint_left.mp (g.layout.dis _ _ hn) hb' hz
  exact hh.symm ▸ cov _ _ le_rfl h₀ rL.site

theorem JumpRoster.support
    (rp : JumpRoster e I F c S D T L E₁ Q₁ w f) (j : ι) (b : B) (hb : b ∉ A) :
    s j b = none := by
  by_contra hn
  let y : MarkSlot s := ⟨(j,b),hn⟩
  obtain ⟨q,d,he,ha,_⟩ := (rp.fires y).tags
  obtain ⟨a,ha',ha''⟩ := ha.ended
  obtain ⟨l,k,hk⟩ := used_index (rp.sub y)
  change v l k = f y at hk
  rw [← hk] at he
  have hx : v l k ∉ Set.range (Paths.finish v) := by
    rintro ⟨i,hh⟩
    obtain ⟨d',hd⟩ := p₁.last i
    rw [← hh,Paths.finish,hd] at he
    contradiction
  have hl := p₁.after l k
  have hr := (p₁.before l k hx).trans (hw₁ l).1
  rw [he] at hl hr
  change u₁ < q.hi at hl
  change q.hi ≤ w₁ at hr
  rw [ha'] at hl hr
  exact hb (cov b a ((pins_strict X I).lt_iff_lt.mp hl).le ((pins_strict X I).le_iff_le.mp hr) ha'')

end AH.Census.Group
