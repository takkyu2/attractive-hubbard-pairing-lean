module

public import Pairing.GuardTable
public import Pairing.BlankRoad
public import Pairing.BinElection

/-! # A varying sampled field forces a strip strictly between two visited times -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I

theorem span_before (hg : ∀ s ∈ G, uncolored I T s)
    (hu : T u = some (x,p)) (hv : T v = some (x,q))
    (he : u < v) (hc : (π₀ v,x) ∈ covered G) :
    ∃ s ∈ G, s.site = x ∧ s.hi = π₀ v ∧ π₀ u ≤ s.lo := by
  obtain ⟨s,hs,hh⟩ := hc
  obtain ⟨hx,hl,hr⟩ := (holds_iff (s := s) (w₀ := (π₀ v,x))).mp hh
  change s.site = x at hx
  subst x
  obtain ⟨_,_,h⟩ := hg _ hs
  refine ⟨s,hs,rfl,le_antisymm (le_of_not_gt fun hn =>
    h.middle _ hl hn q ((fine_some I T).mpr ⟨_,rfl,hv⟩)) hr,?_⟩
  exact le_of_not_gt fun hn => h.middle _ hn ((pins_strict X I he).trans_le hr)
    p ((fine_some I T).mpr ⟨_,rfl,hu⟩)

theorem span_change (hg : ∀ s ∈ G, uncolored I T s)
    (hu : T u = some (x,p)) (hv : T v = some (x,q))
    (he : u ≤ v) (hc : ∀ w, u < w → w ≤ v → (π₀ w,x) ∈ covered G)
    (hn : φ (π₀ u,x) ≠ φ (π₀ v,x)) :
    ∃ s ∈ G, s.site = x ∧ π₀ u ≤ s.lo ∧ s.hi ≤ π₀ v ∧ gradient φ s ≠ 0 := by
  induction v using WellFoundedLT.induction generalizing q with
  | ind v ih =>
    have huv : u < v := lt_of_le_of_ne he (fun h => hn (by rw [h]))
    obtain ⟨s,hs,hx,hh,hl⟩ := span_before hg hu hv huv (hc v huv le_rfl)
    by_cases hz : gradient φ s = 0
    · obtain ⟨_,_,hg'⟩ := hg _ hs
      obtain ⟨w,hw,hb⟩ := (fine_some I T).mp hg'.first
      rw [gradient,sub_eq_zero,Span.right,Span.left,hx,hh,← hw] at hz
      rw [hx] at hb
      have hwv : w < v := (pins_strict X I).lt_iff_lt.mp (hw.trans_lt (s.lt.trans_eq hh))
      have huw := (pins_strict X I).le_iff_le.mp (hl.trans_eq hw.symm)
      obtain ⟨a,ha,hy,ha₀,ha₁,hd⟩ := ih w hwv hb huw
        (fun z h₁ h₂ => hc z h₁ (h₂.trans hwv.le)) (fun he' => hn (he'.trans hz.symm))
      exact ⟨a,ha,hy,ha₀,ha₁.trans (pins_strict X I hwv).le,hd⟩
    exact ⟨s,hs,hx,hl,hh.le,hz⟩

end AH.Census.Group.Heat.Motion.Passage
