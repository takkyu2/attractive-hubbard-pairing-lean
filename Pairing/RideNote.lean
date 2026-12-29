module

public import Pairing.RideStation
public import Pairing.RideTrace
public import Pairing.WordReplay

/-! # Reading each letter directly on the observed component -/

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
local notation "𝒟" => Deck e I F c S D T L

open Wick.Clock.ArrayCore
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {Y : Finset X}
  {ι : Type} [Fintype ι] [Nonempty J] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L} {x y : ι → X}
local notation "t₀" => (pinSlot X I)
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

def letter (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (a₁ a₂ : Fin (side n))
    (j : Deck e I F c S D T L) (b : B) (d : Dir I) :=
  let A := display e I F c S D T L
  ∃ k : Deck e I F c S D T L, sameRide A j k ∧ during A (pinSlot X I a₁) (pinSlot X I a₂) k ∧
    (∃ r t, A k = .move r t ∧ Tagged e F c S T (D b) false r) ∧
    AH.offset δ d = (A k).leaves.2 - (A k).enters.2

local notation "𝓛" => letter e δ F c S D T L a₁ a₂

variable (g : Scan e δ F c S D T K L h) (p : Paths (display e I F c S D T L) (pinSlot X I a₁) m v)
  (r : JumpRoster e I F c S D T L (Paths.used v) (replay e δ D x s) w f)
  (o : assigned v f (crew s)) (hs : Spelling δ e (replay e δ D x s) (crew s) s (Equiv.refl _))
  {j₀ : Deck e I F c S D T L} {j' : ι}
  (ht : TraceTo (display e I F c S D T L) (pinSlot X I a₁) (pinSlot X I a₂) Y j₀ (m j') (v j'))
include g r o hs ht

omit ht g o in
theorem JumpRoster.read_direction (a : MarkSlot s) :
    direction δ (s (crew s a) (slotOf s a)) =
      (𝒜 (f a)).leaves.2 - (𝒜 (f a)).enters.2 := by
  have hh := (r.fires a).sites
  rw [hh.1,hh.2]
  exact hs.delta a

include p in
theorem JumpRoster.letter_iff (b : B) (d : Dir I) :
    s j' b = some d ↔ 𝓛 j₀ b d := by
  have gg := g.tiled (t := 0) (U := 0) (μ := 0) (β := 0)
  constructor
  · intro he
    let a : MarkSlot s := ⟨(j',b),by change s j' b ≠ none; rw [he]; simp⟩
    obtain ⟨k,hk⟩ := o a
    obtain ⟨u,t,hu,hu',_⟩ := (r.fires a).tags
    have hv := (ht.visits gg g.progress (j := f a)).mp ⟨k,hk.symm⟩
    refine ⟨f a,hv.1,hv.2,⟨u,t,hu,hu'⟩,?_⟩
    rw [← r.read_direction hs a]
    change _ = direction δ (s j' b)
    rw [he]
    rfl
  rintro ⟨k,hk,hd,⟨u,t,he,hu⟩,hδ⟩
  obtain ⟨l,rfl⟩ := (ht.visits gg g.progress).mpr ⟨hk,hd⟩
  obtain ⟨a,ha⟩ := r.cover _ (Paths.uses j' l) _ _ he
  obtain ⟨l',hl'⟩ := o a
  have hj : crew s a = j' := (p.shared gg _ _ _ _ (hl'.symm.trans ha)).1
  obtain ⟨u',t',he',hu',_⟩ := (r.fires a).tags
  rw [ha,he] at he'
  obtain ⟨rfl,rfl⟩ := Placed.move.inj he'
  have hb : slotOf s a = b := hu'.bin g.layout hu
  have hn : s (crew s a) (slotOf s a) ≠ none := a.property
  have he₁ := r.read_direction hs a
  rw [ha,← hδ] at he₁
  rw [← hj,← hb]
  cases hh : s (crew s a) (slotOf s a) with
  | none => exact (hn hh).elim
  | some d' =>
    rw [hh] at he₁
    exact congrArg some (g.simple.inj (show AH.offset δ d' = AH.offset δ d from he₁))

end AH.Census.Group
