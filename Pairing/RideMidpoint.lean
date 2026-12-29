module

public import Pairing.RideClock

/-! # A free clock row separating entire bins meets only quiet tiles -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝒜" => display e₉ I c₉ () S D T L
local notation "𝒢" => Scan e₉ δ c₉ () S D T K L h

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}
local notation "𝓡" => (Ribbon S D L)

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] in
theorem MidClock.split_bin (hm : MidClock ω D u) (b : B) :
    (D b).stop ≤ u.val ∨ u.val ≤ (D b).first := by
  obtain ⟨(i|i)|(i|i),rfl⟩ := ω.surjective b
  · exact .inl (hm.left i)
  · exact .inr (hm.right i)
  · exact .inl (hm.early i)
  exact .inr (hm.late i)

theorem MidClock.still (hm : MidClock ω D u) (g : 𝒢) (r : 𝓡)
    (hu : T u = none) : stillAt 𝒜 (t₀ u) := by
  intro i hi ht
  have hp := (Placed.live_pins (g.valid i)).1
  have hn : (𝒜 i).enters.1 ≠ t₀ u := by
    intro he
    rw [he,fine_slot,hu] at hp
    contradiction
  obtain ⟨P,hP⟩ := i
  change P.live = true at hi
  change P.enters.1 ≠ t₀ u at hn
  change P.enters.1 ≤ t₀ u ∧ t₀ u < P.leaves.1 at ht
  cases P with
  | quiet s p => exact ⟨s,congrArg (Placed.quiet s) hi⟩
  | move s d =>
    obtain ⟨b,ha,hd⟩ := hP
    obtain ⟨j,l,l',_,hh,_,rfl⟩ := hd
    obtain ⟨k,m,m',_,hh',_,rfl⟩ := ha
    have h₁ : ((D b).stage l).val < u.val :=
      (pins_strict X I).lt_iff_lt.mp (lt_of_le_of_ne ht.1 hn)
    have h₂ : u.val < ((D b).stage m').val := (pins_strict X I).lt_iff_lt.mp ht.2
    rcases hm.split_bin b with hx|hx
    · exact (h₂.not_ge ((r.where_in hh'.right.1).2.le.trans hx)).elim
    exact (h₁.not_ge (hx.trans (r.where_in hh.left.1).1)).elim

end AH.Census.Group
