module

public import Pairing.RideWord
public import Pairing.ClockSpot

/-! # Position at a physical pin from the unique times of the letters -/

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
local notation "𝗖" => (pinSlot X I)

def assignedTimes (w : Windows D a) (j : ι) : Slots D (a j) :=
  fun l => w ⟨(j,l.val),l.property⟩

local notation "𝗠" => (assignedTimes w j)
local notation "𝗡" => (Passage.location D δ (x j) (a j) 𝗠)

variable [Nonempty J]
local notation "𝗥" => (replay e δ D x a)
local notation "𝗦" => (Spelling δ e 𝗥 (crew a) a (Equiv.refl _))
local notation "𝗧" => (curve e I D 𝗥 w (crew a) x j)

omit [Fintype ι] in
theorem assigned_time (k : MarkSlot a) :
    moment X I D 𝗥 w k < 𝗖 u ↔ orderAt D (a (crew a k))
      (assignedTimes w (crew a k)) (slotOf a k) < u.val := by
  obtain ⟨⟨j,b⟩,hb⟩ := k
  change a j b ≠ none at hb
  rw [moment,Sweep.tick,pinSlot,stamp_lt]
  refine ⟨?_,fun h => .inl ?_⟩
  · rintro (h|⟨_,h⟩)
    · change orderAt D (a j) (assignedTimes w j) (Subtype.val (⟨b,hb⟩ : Steps (a j))) < _
      rw [move_time]
      exact h
    exact ((Fin.le_last _).not_gt h).elim
  change orderAt D (a j) (assignedTimes w j) (Subtype.val (⟨b,hb⟩ : Steps (a j))) < _ at h
  rw [move_time] at h
  exact h

theorem Spelling.at_row (h₁ : 𝗦) (u : Fin (side n)) :
    𝗧 (𝗖 u) = 𝗡 u := by
  rw [curve,Passage.location,walked,before,sum_filter,← h₁.subtotal j (fun b =>
    orderAt D (a j) 𝗠 b < u.val)]
  refine congrArg (x j + ·) (sum_congr rfl ?_)
  intro k _
  by_cases he : crew a k = j
  · subst j
    simp only [assigned_time, replay, true_and]
  simp [he]

end AH.Census.Group
