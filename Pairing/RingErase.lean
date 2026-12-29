module

public import Pairing.PhysicalTile
public import Pairing.PinEdit

/-! # Candidate clocks and live amplitudes are invariant under erasure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable {T' : Record X (side n)} {l r l' r' i : ℕ}
local notation "Φ'" => projected e S T'

omit [Fintype X] [AddCommGroup X]
variable (hs : b.indices ⊆ S) (hc : sameClock T T')
include hs hc

theorem ring_iff (j : J) (i : ℕ) : ringsAt b Φ j i ↔ ringsAt b Φ' j i := by
  by_cases hi : i < b.len
  · simp only [ringsAt,projected_mark hs hi,hc _ _]
  exact iff_of_false (fun ⟨_,he⟩ => hi he.1) (fun ⟨_,he⟩ => hi he.1)

theorem interval_iff : Interval b Φ j l r ↔ Interval b Φ' j l r := by
  have h := ring_iff (e := e) hs hc j
  constructor
  · intro a
    exact ⟨(h _).mp a.left,(h _).mp a.right,a.lt,fun i hi => a.empty i ((h i).mpr hi)⟩
  intro a
  exact ⟨(h _).mpr a.left,(h _).mpr a.right,a.lt,fun i hi => a.empty i ((h i).mp hi)⟩

theorem window_iff : Window b Φ j k l r l' r' ↔ Window b Φ' j k l r l' r' := by
  constructor
  · exact fun a => ⟨(interval_iff hs hc).mp a.a,(interval_iff hs hc).mp a.d,a.pos⟩
  exact fun a => ⟨(interval_iff hs hc).mpr a.a,(interval_iff hs hc).mpr a.d,a.pos⟩

theorem same_choices (j k : J) (h : ℕ) : choices b Φ j k h = choices b Φ' j k h := by
  ext
  simp only [choice_iff,available,window_iff hs hc]

theorem same_live (j k : J) (i : ℕ) :
    liveAmplitude T b Φ j k t β i = liveAmplitude T' b Φ' j k t β i := by
  have hr : pairRing b Φ j k = pairRing b Φ' j k := by
    funext u
    simp only [pairRing,ring_iff hs hc]
  have ha (W : Finset (Coord n)) : Group.active T W = Group.active T' W := by
    ext i
    unfold Group.active
    rw [mem_filter,mem_filter]
    exact and_congr Iff.rfl (hc.empty _)
  simp only [liveAmplitude,stages,lengthAt,hr,ha]

theorem same_price (j k : J) (h : ℕ) :
    liveMass T b Φ j k t β h = liveMass T' b Φ' j k t β h := by
  simp only [liveMass,same_choices hs hc,same_live hs hc]

end AH.Census.Group
