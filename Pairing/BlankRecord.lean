module

public import Pairing.RingErase
public import Pairing.PreparedLaw
public import Pairing.StreamPins

/-! # The canonical record retaining the sites but none of their colours -/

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

def blankRecord (T : Record X (side n)) : Record X (side n) :=
  fun v => (T v).map fun p => (p.1,false)

omit [Fintype X] [AddCommGroup X] in
theorem clock_blank : sameClock T (blankRecord T) := by
  intro v x
  cases he : T v with
  | none => simp [blankRecord,he]
  | some q => obtain ⟨y,b⟩ := q; simp [blankRecord,he]

omit [Fintype X] [AddCommGroup X] in
theorem blank_eq (hc : sameClock T T') : blankRecord T = blankRecord T' := by
  funext v
  cases he : T v with
  | none => simp [blankRecord,he,(hc.empty v).mp he]
  | some q =>
    obtain ⟨x,p⟩ := q
    obtain ⟨p',he'⟩ := (hc v x).mp ⟨p,he⟩
    simp [blankRecord,he,he']

omit [Fintype X] [AddCommGroup X] in
theorem occupied_clock (hc : sameClock T T') : occupiedSteps T = occupiedSteps T' := by
  ext v
  simp only [occupiedSteps,mem_filter,ne_eq,hc.empty v]

theorem paint_same (hc : sameClock T T') (φ : Node X I (side n) → ℝ) :
    Pulse.paint I T φ = Pulse.paint I T' φ := by
  funext v
  cases he : T v with
  | none => simp [Pulse.paint,he,(hc.empty v).mp he]
  | some q =>
    obtain ⟨x,p⟩ := q
    obtain ⟨p',he'⟩ := (hc v x).mp ⟨p,he⟩
    simp [Pulse.paint,he,he']

omit [Fintype X] [AddCommGroup X]
variable (hs : b.indices ⊆ S)
include hs

theorem blank_mark {p : Bool} (hm : b.marks (projected e S (blankRecord T)) j i p) :
    p = false := by
  have hp := (projected_mark hs hm.1).mp hm
  obtain ⟨q,hq⟩ := (clock_blank _ _).mpr ⟨p,hp⟩
  simp [blankRecord,hq] at hp
  exact hp

theorem blank_stays : stays F c b (projected e S (blankRecord T)) :=
  ⟨fun _ => false,fun _ _ _ _ => blank_mark hs⟩

theorem frequent_copy (hc : sameClock T T') (hf : frequent F c b Φ L) : frequent F c b Φ' L := by
  intro j' hj a ha
  obtain ⟨u,p,h₁,h₂,h₃⟩ := hf j' hj a ha
  obtain ⟨q,hq⟩ := (ring_iff (e := e) hs hc j' u).mp ⟨p,h₃⟩
  exact ⟨u,q,h₁,h₂,hq⟩

end AH.Census.Group
