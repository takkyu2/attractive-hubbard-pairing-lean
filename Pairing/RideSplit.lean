module

public import Pairing.RideTrace
public import Pairing.WordReplay
public import Pairing.HeatSeed
import Mathlib.Tactic.Abel

/-! # A seed at a bin boundary fixes the sum of the two earlier displacements -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}

open Wick.Clock.ArrayCore
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {Y : Finset X}
  {ι : Type} [Fintype ι] [Nonempty J] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L} {x y : ι → X}
local notation "t₀" => (pinSlot X I)

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (ω : Heat.Windows V W P Q B)

structure MidClock (ω : Heat.Windows V W P Q B) (D : B → Bin n) (z₀ : Fin (side n)) : Prop where
  left : ∀ v, (D (ω.first v)).stop ≤ z₀.val
  right : ∀ w, z₀.val ≤ (D (ω.second w)).first
  early : ∀ a, (D (ω.early a)).stop ≤ z₀.val
  late : ∀ q, z₀.val ≤ (D (ω.late q)).first

variable {ρ : Type} [Fintype ρ] {q : ρ → Leap B J} {w' : Tickets D q} {θ : ρ → ι}
  {a : ρ ≃ MarkSlot s} (r : Ribbon S D L) (hm : MidClock ω D z₀)
include hm r

omit [Fintype V] [Fintype W] [Fintype P] [Fintype Q] [Fintype ρ] [Nonempty J] in
theorem MidClock.bin_time (b : B) (t : Fin (D b).len) :
    Sweep.tick (Sweep.width X I) ((D b).stage t.val) < t₀ z₀ ↔ (D b).stop ≤ z₀.val := by
  have h := r.where_in t.isLt
  rw [Sweep.tick,pinSlot,stamp_lt]
  constructor
  · rintro (hh|⟨_,hh⟩)
    · obtain ⟨v|v,he⟩ := ω.surjective b
      · cases v with
        | inl v => rw [← he]; exact hm.left v
        | inr v =>
          have hr := hm.right v
          simp only [Heat.Windows.second] at hr
          rw [he] at hr
          omega
      cases v with
      | inl v => rw [← he]; exact hm.early v
      | inr v =>
        have hr := hm.late v
        simp only [Heat.Windows.late] at hr
        rw [he] at hr
        omega
    exact ((Fin.le_last _).not_gt hh).elim
  exact fun hh => .inl (h.2.trans_le hh)

omit [Nonempty J] in
theorem Spelling.midpoint (hs : Spelling δ e q θ s a) (i : ι) :
    curve e I D q w' θ x i (t₀ z₀) =
      x i + Heat.dest δ (s i ∘ ω.early) + Heat.dest δ (s i ∘ ω.first) := by
  let G (b : B) := (D b).stop ≤ z₀.val
  have hr (b) (h : z₀.val ≤ (D b).first) : ¬ G b := by
    have h₁ := r.long b
    have h₂ := r.pos
    unfold G Bin.stop
    omega
  have hx (k) : moment X I D q w' k < t₀ z₀ ↔ G (q k).bin :=
    MidClock.bin_time ω r hm _ (w' k)
  rw [curve]
  simp only [hx,hs.subtotal i G]
  rw [← Equiv.sum_comp ω]
  simp only [Fintype.sum_sum_type,Heat.dest,Function.comp_apply,G,
    show ∀ v, (D (ω (.inl (.inl v)))).stop ≤ z₀.val from hm.left,
    show ∀ v, (D (ω (.inr (.inl v)))).stop ≤ z₀.val from hm.early,
    show ∀ v, ¬ (D (ω (.inl (.inr v)))).stop ≤ z₀.val from fun v => hr _ (hm.right v),
    show ∀ v, ¬ (D (ω (.inr (.inr v)))).stop ≤ z₀.val from fun v => hr _ (hm.late v),
    ite_true,ite_false,sum_const_zero,add_zero,Heat.Windows.first,Heat.Windows.early]
  abel

end AH.Census.Group
