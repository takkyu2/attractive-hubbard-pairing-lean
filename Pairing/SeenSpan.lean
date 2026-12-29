module

public import Pairing.GapLocation

/-! # Every interior interval is represented, including those that cross a bin cut -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
open Wick.Clock.ArrayCore


variable {s : Strip X I (side n)}

omit [Fintype B] in
theorem quiet_seen (ha : availableBlock e F c S D T L (.quiet s p)) (x : s.Idx) :
    s.pos x ∈ Set.range (position Λ 𝒜) :=
  ⟨⟨⟨.quiet s p,ha⟩,x⟩,rfl⟩

omit [Fintype B] in
theorem paired_seen (ha : Tagged e F c S T (D i) p s)
    {s' : Strip X I (side n)} (hb : Tagged e F c S T (D i) (!p) s') (x : s.Idx) :
    s.pos x ∈ Set.range (position Λ 𝒜) := by
  cases p
  · have hh : availableBlock e F c S D T L (.move s s') := ⟨i,ha,hb⟩
    exact ⟨⟨⟨.move s s',hh⟩,Sum.inl x⟩,rfl⟩
  have hh : availableBlock e F c S D T L (.move s' s) := ⟨i,hb,ha⟩
  exact ⟨⟨⟨.move s' s,hh⟩,Sum.inr x⟩,rfl⟩

variable (a : Ribbon S D L) (g : Scan e δ F c S D T K L h)
  (hj : Group.interior e δ F c j)
include a g hj

theorem Ribbon.seen_here (hl : l < (D i).len) (hr : r < (D i).len)
    (ho : (D i).stage l < (D i).stage r) (hg : deserted T (e j) ((D i).stage l) ((D i).stage r))
    (hv : T ((D i).stage l) = some (e j,p)) (hw : T ((D i).stage r) = some (e j,q))
    (x : (spanAt I (e j) ho).Idx) :
    (spanAt I (e j) ho).pos x ∈ Set.range (position Λ 𝒜) := by
  have hi := a.one_bin hl hr ho hg hv hw
  have hb := a.straight i
  have hs := a.fill.1.sub i
  by_cases he : p = q
  · subst q
    have hh := hi.short (g.read.pins i) hj.1
    have hh' : ((D i).stage r).val ≤ ((D i).stage l).val + 4*L := by
      rw [hb _ hl,hb _ hr]; omega
    exact quiet_seen (s := spanAt I (e j) ho) (p := p)
      ⟨hg.pin ho hv hw,a.available hj.1 ho hg hv hw (a.sub hl) (a.sub hr) hh'⟩ x
  have hq : q = !p := by cases q <;> cases p <;> first | rfl | exact (he rfl).elim
  subst q
  have ht : Switch (D i) Φ j p l r :=
    ⟨(projected_mark hs hl).mpr hv,(projected_mark hs hr).mpr hw,hi.lt,
      fun z p' hz => hi.empty z ⟨p',hz⟩⟩
  obtain ⟨j',l',r',hj',_,ht',_⟩ := (g.read.moves i).partner g.simple hj ht
  exact paired_seen (i := i) (p := p) (s := spanAt I (e j) ho)
    (s' := fineSpan I (e j') hb ht'.ordered ht'.right.1)
    ⟨j,l,r,hb,ht,hj.1,rfl⟩ ⟨j',l',r',hb,ht',hj',rfl⟩ x

theorem Ribbon.cover_gap (hjoin : coherent F c D Φ L) (ho : v < w)
    (hg : deserted T (e j) v w) (hv : T v = some (e j,p)) (hw : T w = some (e j,q))
    (hv' : Wire.zIndex n v ∈ S) (hw' : Wire.zIndex n w ∈ S)
    (x : (spanAt I (e j) ho).Idx) :
    (spanAt I (e j) ho).pos x ∈ Set.range (position Λ 𝒜) := by
  obtain ⟨i,l,hl,rfl⟩ := a.member hv'
  obtain ⟨k,r,hr,rfl⟩ := a.member hw'
  by_cases he : i = k
  · subst k
    exact a.seen_here g hj hl hr ho hg hv hw x
  obtain ⟨rfl,hd⟩ := a.seam_span g.read.pins hj.1 he hl hr ho hg hjoin hv hw
  exact quiet_seen (s := spanAt I (e j) ho) (p := p)
    ⟨hg.pin ho hv hw,a.available hj.1 ho hg hv hw hv' hw' hd⟩ x

end AH.Census.Group
