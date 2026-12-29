module

public import Pairing.PathTime
public import Pairing.TakenBins

/-! # A walk cannot visit two distinct sites of a stationary bin -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Paths
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)} {A : σ → Placed n X}
  {E : Finset σ} {l r : κ → σ}

variable {u : Fin (n+1)} {m : κ → ℕ} {v : ∀ i, Fin (m i+2) → σ}


variable (p : Paths A u m v)
include p

theorem leave_le (i : κ) {a b : Fin (m i+2)} (h : a < b) :
    (A (v i a)).leaves.1 ≤ (A (v i b)).enters.1 := by
  revert h
  refine Fin.lastCases (fun hh => (not_lt_of_ge (Fin.le_last b) hh).elim) (fun k hk => ?_) a
  rw [p.link]
  exact (p.rising i).monotone (show k.succ ≤ b from hk)

theorem constant (i : κ) {a b : Fin (m i+2)} (h : a ≤ b)
    (hq : ∀ k, a ≤ k → k ≤ b → (A (v i k)).enters.2 = (A (v i k)).leaves.2) :
    (A (v i a)).enters.2 = (A (v i b)).enters.2 := by
  suffices ∀ k, a ≤ k → k ≤ b → (A (v i a)).enters.2 = (A (v i k)).enters.2 from this b h le_rfl
  intro k
  induction k using Fin.induction with
  | zero =>
    intro ha _
    rw [le_antisymm ha (Fin.zero_le _)]
  | succ j ih =>
    intro ha hb
    rcases ha.eq_or_lt with rfl|ht
    · rfl
    have hl : a ≤ j.castSucc := Nat.le_of_lt_succ ht
    have hr : j.castSucc ≤ b := Fin.castSucc_lt_succ.le.trans hb
    exact (ih hl hr).trans ((hq _ hl hr).trans (congrArg Prod.snd (p.link i j)))

end AH.Wick.Clock.Paths

namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "𝒵" => allocated e I F c S D T L

omit [AddCommGroup X] [Fintype X] [Fintype I] in
theorem Straight.closed {u v w : Fin (side n)} (hb : Straight b) (hu : Wire.zIndex n u ∈ b.indices)
    (hv : Wire.zIndex n v ∈ b.indices) (h₁ : u ≤ w) (h₂ : w ≤ v) : Wire.zIndex n w ∈ b.indices := by
  rcases h₁.eq_or_lt with h|hl
  · rwa [← h]
  rcases h₂.eq_or_lt with h|hr
  · rwa [h]
  obtain ⟨a,ha,he⟩ := mem_image.mp hu
  obtain ⟨c,hc,hf⟩ := mem_image.mp hv
  have hx : b.stage a = u := by rw [Bin.stage,he,Equiv.symm_apply_apply]
  have hy : b.stage c = v := by rw [Bin.stage,hf,Equiv.symm_apply_apply]
  subst u v
  obtain ⟨j,_,hj,hh⟩ := hb.middle (mem_range.mp hc)
    ((hb.lt (mem_range.mp ha) (mem_range.mp hc)).mp (hl.trans hr)) hl hr
  rw [← hh,Bin.stage,Equiv.apply_symm_apply]
  exact b.slot_mem (hj.trans (mem_range.mp hc))

variable {ι : Type} {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L} {u : Stamp (side n) (Sweep.width X I)}

def spotted (T : Record X (side n)) (b : Bin n) (P : Block X I n) (x : X) :=
  ∃ a, P = .quiet a true ∧ a.site = x ∧ ∃ w ∈ track T a, Wire.zIndex n w ∈ b.indices

variable (p : Paths (display e I F c S D T L) u m v) (hf : Layout S D)
  {i : B} (hs : Straight (D i)) (hc : stays F c (D i) (projected e S T))
include p hf hs hc

theorem visit_order {z : ι} {a b : Fin (m z+2)} {x y : X} (hab : a ≤ b)
    (ha : spotted T (D i) (𝒜 (v z a)) x) (hb : spotted T (D i) (𝒜 (v z b)) y) :
    x = y := by
  obtain ⟨s,ha,rfl,q,hq,hq'⟩ := ha
  obtain ⟨t,hb,rfl,r,hr,hr'⟩ := hb
  suffices (𝒜 (v z a)).enters.2 = (𝒜 (v z b)).enters.2 by rw [ha,hb] at this; exact this
  apply p.constant z hab
  intro k h₁ h₂
  have hh : availableBlock e F c S D T L (𝒜 (v z k)) := (v z k).property
  cases he : 𝒜 (v z k) with
  | quiet => rfl
  | move x y =>
    rw [he] at hh
    obtain ⟨j,ht,hy⟩ := hh
    obtain ⟨w,hw,hw'⟩ := hy.started
    have hk : a < k := lt_of_le_of_ne h₁ (by rintro rfl; rw [ha] at he; contradiction)
    have hl := p.leave_le z hk
    have hu := (p.rising z).monotone h₂
    change (𝒜 (v z k)).enters.1 ≤ (𝒜 (v z b)).enters.1 at hu
    rw [ha,he] at hl
    rw [he,hb] at hu
    change s.hi ≤ y.lo at hl
    change y.lo ≤ t.lo at hu
    obtain ⟨_,_,l,_,hl'⟩ := mem_filter.mp hq
    obtain ⟨_,_,l',hr₀,_⟩ := mem_filter.mp hr
    rw [hw] at hl hu
    have ha' := stamp_lt.mp (show gateSlot q l < pinSlot X I w from hl'.trans_le hl)
    have hb' := stamp_lt.mp (show pinSlot X I w < gateSlot r l' from hu.trans_lt hr₀)
    have hw₀ := hs.closed hq' hr' (ha'.elim le_of_lt fun h => h.1.le)
      (hb'.elim le_of_lt fun h => h.1.le)
    have hij : i = j := of_not_not fun hn => disjoint_left.mp (hf.dis i j hn) hw₀ hw'
    subst j
    exact (ht.changes hc).elim

theorem visit_unique {z : ι} {a b : Fin (m z+2)} {x y : X}
    (ha : spotted T (D i) (𝒜 (v z a)) x) (hb : spotted T (D i) (𝒜 (v z b)) y) :
    x = y := by
  rcases le_total a b with h|h
  · exact visit_order p hf hs hc h ha hb
  exact (visit_order p hf hs hc h hb ha).symm

end AH.Census.Group
