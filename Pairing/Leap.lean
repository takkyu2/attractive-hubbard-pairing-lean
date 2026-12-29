module

public import Pairing.Catalog
public import Pairing.JumpProb
public import Pairing.Curve

/-! # A move is read by a bin, an oriented edge and a single window index -/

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
local notation "Λ" => lines δ t U μ β T

variable {T' : Record X (side n)}
local notation "t₁" => (Sweep.tick (Sweep.width X I))

/-- The positive entry of the fermionic line is at row arrival and column departure. -/
structure Leap (B J : Type) where
  bin : B
  departure : J
  arrival : J

instance [Fintype B] [Fintype J] : Fintype (Leap B J) :=
  Fintype.ofInjective (fun z => (z.bin,z.departure,z.arrival)) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simpa using h)

def Fired (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (z : Leap B J) (u : Fin (D z.bin).len)
    (P : Block X I n) : Prop :=
  F z.arrival = c ∧ F z.departure = c ∧
  ∃ (l r l' r' : ℕ) (hb : Straight (D z.bin))
    (ha : Switch (D z.bin) (projected e S T) z.arrival false l r)
    (hd : Switch (D z.bin) (projected e S T) z.departure true l' r'),
    u.val = max l l' ∧
    P = .move (fineSpan I (e z.arrival) hb ha.ordered ha.right.1)
      (fineSpan I (e z.departure) hb hd.ordered hd.right.1)

variable {P : Block X I n} {z : Leap B J} {u : Fin (D z.bin).len}
local notation "Z" => D z.bin
local notation "A" => chooseTime T Z Φ z.arrival z.departure t β h u
local notation "H" => liveMass T Z Φ z.arrival z.departure t β h
local notation "Π₀" => t₁ (Bin.stage Z u.val)

variable (f : Fired e F c S D T z u P)

theorem fired_of_tags {i : B} {s d : Strip X I (side n)}
    (ha : Tagged e F c S T (D i) false s) (hd : Tagged e F c S T (D i) true d) :
    ∃ z : Leap B J, ∃ u : Fin (D z.bin).len, Fired e F c S D T z u (.move s d) := by
  obtain ⟨j,l,r,hb,h₁,hj,rfl⟩ := ha
  obtain ⟨k,l',r',_,h₂,hk,rfl⟩ := hd
  exact ⟨⟨i,k,j⟩,⟨max l l',max_lt h₁.left.1 h₂.left.1⟩,hj,hk,l,r,l',r',hb,h₁,h₂,rfl,rfl⟩

include f

theorem Fired.tags :
    ∃ s d, P = .move s d ∧ Tagged e F c S T Z false s ∧ Tagged e F c S T Z true d := by
  obtain ⟨hj,hk,l,r,l',r',hb,ha,hd,_,he⟩ := f
  exact ⟨_,_,he,⟨_,l,r,hb,ha,hj,rfl⟩,⟨_,l',r',hb,hd,hk,rfl⟩⟩

theorem Fired.sites : P.enters.2 = e z.departure ∧ P.leaves.2 = e z.arrival := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := f
  exact ⟨rfl,rfl⟩

theorem Fired.charged : (P.tile Λ).charged := by
  obtain ⟨_,_,rfl,_⟩ := f.tags
  rfl

variable [Fintype B] (g : Scan e δ F c S D T K L h)
include g

theorem Fired.edge : ∃ a, e z.arrival = src δ a ∧ e z.departure = dst δ a := by
  obtain ⟨hj,hk,l,r,l',r',hb,ha,hd,_,_⟩ := f
  exact ((g.read.moves z.bin).coupled hj hk ha hd).2.2

theorem Fired.ne : z.arrival ≠ z.departure := by
  obtain ⟨a,ha,hd⟩ := f.edge g
  exact fun he => (Strong.arc_distinct g.simple a) (hd.symm.trans ((congrArg e he.symm).trans ha))

theorem Fired.volume :
    (P.tile Λ).volume ^ 2 = H * A := by
  obtain ⟨hj,hk,l,r,l',r',hb,ha,hd,hu,rfl⟩ := f
  obtain ⟨hw,hi,a,h₁,h₂⟩ := (g.read.moves z.bin).coupled hj hk ha hd
  have he := hw.physical_overlap hb (g.layout.sub _) g.simple h₁ h₂ t U μ β
  rw [← hu] at he hi
  exact (congrArg (fun r : ℝ => r^2) he).trans (split_time hi)

theorem Fired.jumps :
    P.lower.lo < Π₀ ∧ Π₀ < P.lower.hi ∧ P.upper.lo < Π₀ ∧ Π₀ < P.upper.hi := by
  obtain ⟨hj,hk,l,r,l',r',hb,ha,hd,hu,rfl⟩ := f
  have hm := ((g.read.moves z.bin).coupled hj hk ha hd).1.pos
  have hh {l r : ℕ} (hlr : l < r) (hr : r < (Z).len) (h₀ : l ≤ u.val) (h₁ : u.val < r) :
      pinSlot X I (Bin.stage Z l) < Π₀ ∧ Π₀ < pinSlot X I (Bin.stage Z r) := by
    refine ⟨stamp_lt.mpr ?_,stamp_lt.mpr (.inl ((hb.lt u.isLt hr).mpr h₁))⟩
    rcases h₀.eq_or_lt with hh|hh
    · exact .inr ⟨congrArg (Bin.stage Z) hh,Fin.castSucc_lt_last _⟩
    exact .inl ((hb.lt (hlr.trans hr) u.isLt).mpr hh)
  exact ⟨(hh hd.ordered hd.right.1 (by omega) (by omega)).1,
    (hh hd.ordered hd.right.1 (by omega) (by omega)).2,
    hh ha.ordered ha.right.1 (by omega) (by omega)⟩

end AH.Census.Group
