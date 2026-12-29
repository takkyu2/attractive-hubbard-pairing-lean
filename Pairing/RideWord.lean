module

public import Pairing.RideNote
public import Pairing.RideSplit

/-! # The word and the position at the seed are independent of the list of other seeds -/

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

open Wick.Clock.ArrayCore
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {Y : Finset X}
  {ι : Type} [Fintype ι] [Nonempty J] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L} {x y : ι → X}
local notation "l₀" => Paths.start v

def readWord (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (a₁ a₂ z₀ : Fin (side n))
    (x : X) : Word B I := fun b =>
  if h : ∃ d, ∃ j : Deck e I F c S D T L, seedAt (display e I F c S D T L) (pinSlot X I z₀) x j ∧
      letter e δ F c S D T L a₁ a₂ j b d then some h.choose else none

variable (g : Scan e δ F c S D T K L h) (p : Paths (display e I F c S D T L) (pinSlot X I a₁) m v)
  (r : JumpRoster e I F c S D T L (Paths.used v) (replay e δ D x s) w f)
  (o : assigned v f (crew s)) (hs : Spelling δ e (replay e δ D x s) (crew s) s (Equiv.refl _))
  {j₀ : Deck e I F c S D T L} {j' : ι}
  (ht : TraceTo (display e I F c S D T L) (pinSlot X I a₁) (pinSlot X I a₂) Y j₀ (m j') (v j'))
  {x' : X} (hj : seedAt (display e I F c S D T L) (pinSlot X I z₀) x' j₀)
include g p r o hs ht hj

theorem JumpRoster.read_word :
    readWord e δ F c S D T L a₁ a₂ z₀ x' = s j' := by
  have gg := g.tiled (t := 0) (U := 0) (μ := 0) (β := 0)
  funext b
  unfold readWord
  split
  · rename_i he
    obtain ⟨j,hj',h⟩ := he.choose_spec
    rw [seedAt.only gg hj' hj] at h
    exact ((r.letter_iff g p o hs ht b _).mpr h).symm
  rename_i he
  cases hd : s j' b with
  | none => rfl
  | some d => exact (he ⟨d,j₀,hj,(r.letter_iff g p o hs ht b _).mp hd⟩).elim

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (ω : Heat.Windows V W P Q B)

theorem JumpRoster.seed_site (d : Ribbon S D L) (hm : MidClock ω D z₀)
    (hx : ∀ i, (𝒜 (l₀ i)).enters.2 = x i) :
    x j' + Heat.dest δ (s j' ∘ ω.early) + Heat.dest δ (s j' ∘ ω.first) = x' := by
  obtain ⟨b,hb⟩ := ht.contains
  obtain ⟨ha,⟨t,ht'⟩,hy⟩ := hj
  rw [← hb] at ha ht' hy
  rw [← hs.midpoint (w' := w) ω d hm,r.on_step g p o ha.1 ha.2.le,
    r.reach g p o hx,hy,sum_eq_zero,add_zero]
  intro a _
  apply ite_eq_right
  rintro ⟨he,_⟩
  obtain ⟨u,v',he',_⟩ := (r.fires a).tags
  rw [he,ht'] at he'
  contradiction

end AH.Census.Group
