module

public import Pairing.BlankRecord

/-! # Prepared clocks give prepared blank records for any move budget -/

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

variable [Fintype B]

omit [Fintype X] [AddCommGroup X] [Fintype B] in
theorem same_rings (hs : b.indices ⊆ S) (hc : sameClock T T') :
    pairRing b Φ j k = pairRing b Φ' j k := by
  funext u
  simp only [pairRing,ring_iff hs hc]

omit [Fintype X] [AddCommGroup X] [Fintype B] in
theorem same_jump (hs : b.indices ⊆ S) (hc : sameClock T T') :
    jumpMass b Φ j k h t β = jumpMass b Φ' j k h t β := by
  simp only [jumpMass,same_choices hs hc,amplitude,lengthAt,same_rings hs hc]

omit [Fintype X] [AddCommGroup X] [Fintype B] in
theorem same_hits (hs : b.indices ⊆ S) (hc : sameClock T T') :
    hits b Φ j k = hits b Φ' j k := by
  simp only [hits_clock,same_rings hs hc]

omit [Fintype I] [Fintype X] in
theorem Prepared.blank {K' : ℕ} (hp : Prepared e δ F c S D T K L h t U β η) (hd : Layout S D) :
    Prepared e δ F c S D (blankRecord T) K' L h t U β η := by
  have hc : sameClock T (blankRecord T) := clock_blank
  have hf b := frequent_copy (hd.sub b) hc (hp.clean.read.pins b)
  have hs (b : B) := blank_stays (e := e) (T := T) (F := F) (c := c) (hd.sub b)
  refine ⟨⟨⟨hf,fun b => .inl (hs b),?_⟩,?_,?_⟩,?_,?_⟩
  · have he : moving F c D (projected e S (blankRecord T)) = ∅ := by
      ext b
      simp [moving,hs b]
    rw [he,card_empty]
    exact Nat.zero_le _
  · refine ⟨fun _ _ => false,fun b j _ i p he => ?_⟩
    exact ⟨fun _ => blank_mark (hd.sub b) he,fun _ => blank_mark (hd.sub b) he⟩
  · intro b j k hj hk hne
    rw [← same_hits (hd.sub b) hc]
    exact hp.clean.rates b hj hk hne
  · intro b j k hj hk hne
    rw [← same_jump (hd.sub b) hc]
    exact hp.rates b j k hj hk hne
  rw [Sweep.lost,← occupied_clock hc]
  exact hp.loss

end AH.Census.Group
