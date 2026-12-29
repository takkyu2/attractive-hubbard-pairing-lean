module

public import Pairing.ActiveRank

/-! # Space and active time radii of every physical contraction -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {s d : Strip X I N} {u v : Node X I N} {p q : Bool}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T


def neighbors (δ : I → X) (x y : X) :=
  x = y ∨ ∃ l : Index X I, (x = tail δ l ∧ y = head δ l) ∨ (y = tail δ l ∧ x = head δ l)

def close (δ : I → X) (T : Record X N) (L : ℕ) (u v : Node X I N) :=
  neighbors δ u.2 v.2 ∧ age I T u ≤ age I T v + 8*L ∧ age I T v ≤ age I T u + 8*L

variable {L : ℕ}

theorem close.flip (h : close δ T L u v) : close δ T L v u := by
  refine ⟨?_,h.2.2,h.2.1⟩
  rcases h.1 with he|⟨l,hl⟩
  · exact .inl he.symm
  exact .inr ⟨l,hl.symm⟩

theorem near_pulse (h : Λ u v ≠ 0) : close δ T L u v := by
  obtain ⟨l,_,hx,rfl,_⟩ := entry_exact h
  exact ⟨.inr ⟨l,.inl ⟨hx,rfl⟩⟩,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem near_quiet (h : s.BoundedBy ℛ p q) (hs : (track T s).card ≤ 4*L)
    (hu : onSpan s u) (hv : onSpan s v) : close δ T L u v := by
  have hu' := age_le h hu hv
  have hv' := age_le h hv hu
  exact ⟨.inl (hu.1.trans hv.1.symm),by omega,by omega⟩

theorem near_cross {r : ℝ} (h : (Placed.move s d).valid ℛ)
    (hr : Piece.regular r ((Placed.move s d).tile Λ))
    (hs : (track T s).card ≤ 4*L) (hd : (track T d).card ≤ 4*L)
    (hu : onSpan s u) (hv : onSpan d v) : close δ T L u v := by
  obtain ⟨i,j,hi⟩ := meet hr
  have hn := (near_pulse (L := L) hi).1
  have he : age I T (s.pos i) = age I T (d.pos j) := by
    exact congrArg (fun z => (ageSet I T z).card) (link_time hi).1
  have h₁ := age_le h.1 hu (on_pos _ i)
  have h₂ := age_le h.1 (on_pos _ i) hu
  have h₃ := age_le h.2.1 hv (on_pos _ j)
  have h₄ := age_le h.2.1 (on_pos _ j) hv
  exact ⟨by rw [hu.1,hv.1]; exact hn,by omega,by omega⟩

theorem near_tile {r : ℝ} {z : Placed (Depth N (width X I)) X}
    (h : z.valid ℛ) (hr : Piece.regular r (z.tile Λ))
    (hl : (foot I T z).card ≤ 4*L)
    (i j : (z.tile Λ).Port) : close δ T L (z.target Λ i) (z.source Λ j) := by
  have hv := (Placed.owns_iff Λ z _).mpr ⟨j,rfl⟩
  cases z with
  | quiet s p =>
    rw [← track_le] at hl
    exact near_quiet h hl (on_pos s i) (on_owns hv)
  | move s d =>
    rw [move_foot] at hl
    have hs := (track_le T s false).le.trans ((card_le_card subset_union_left).trans hl)
    have hd := (track_le T d true).le.trans ((card_le_card subset_union_right).trans hl)
    change Span.JoinedIdx s d at i
    cases i with
    | inl i =>
      rcases hv with hv|hv
      · exact near_quiet h.1 hs (on_pos s i) (on_owns hv)
      exact near_cross h hr hs hd (on_pos s i) (on_owns hv)
    | inr i =>
      rcases hv with hv|hv
      · exact (near_cross h hr hs hd (on_owns hv) (on_pos d i)).flip
      exact near_quiet h.2.1 hd (on_pos d i) (on_owns hv)

end AH.Sweep.Panel
