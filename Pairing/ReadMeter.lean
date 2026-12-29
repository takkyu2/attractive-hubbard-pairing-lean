module

public import Pairing.Meter

/-! # Sandwiching each window contribution by the recorded renewal runs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

def constantPin (b : Bin n) (R : Tape n J) (j : J) (p : Bool) :=
  ∀ i q, b.marks R j i q → q = p

variable (hb : Straight b) (hs : b.indices ⊆ S) (hf : frequent F c b (projected e S T) L)
  (hj : F j = c) (hk : F k = c)
local notation "ℬ" => strength e I F c S T L j k
local notation "𝒨" => meter T b Φ j k

include hs hf hj

theorem Resides.read (ha : Resides e F c S T L j p v a)
    (hv : v ∈ b.indices) (hg : v ∉ b.guards L) :
    ∃ (l r : ℕ) (hi : Interval b Φ j l r), a = fineSpan I (e j) hb hi.lt hi.bound ∧
      b.marks Φ j l p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hv,hv'⟩ := b.middle L (mem_range.mp hi) hg
  obtain ⟨l,r,ha',hl,hr⟩ := enclosing hf hj (i := i) (by omega) (by omega)
  obtain ⟨he,hp,_⟩ := ha'.identify hb hs hl hr ha
  exact ⟨l,r,ha',he,hp⟩

include hb

theorem live_match (I : Type) [Fintype I] (hu : constantPin b Φ j p)
    (hv : v ∈ b.indices) (hg : v ∉ b.guards L) (ht : tape T v = none) :
    liveAt e I F c S T L j v = if p then 1 else 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hv,hv'⟩ := b.middle L (mem_range.mp hi) hg
  obtain ⟨l,r,ha',hl,hr⟩ := enclosing hf hj (i := i) (by omega) (by omega)
  have hw := ha'.resides hb hs I (v := b.slot i) hf hj hu (ha'.at_time hb hs I hl hr ht)
  cases p
  · rw [liveAt,ite_eq_right]
    · rfl
    rintro ⟨d,hd⟩
    exact Bool.false_ne_true (hw.unique hd).2
  rw [liveAt,ite_eq_left ⟨_,hw⟩]
  rfl

include hk

theorem lower_meter (I : Type) [Fintype I] (h : ℕ) (hu : constantPin b Φ j false)
    (hw : constantPin b Φ k true) (v : Coord n) : 𝒨 h v ≤ strength e I F c S T L j k v := by
  by_cases he : ∃ i ∈ choices b Φ j k h, v ∈ runsAt T b Φ j k i
  · obtain ⟨i,hi,hv⟩ := he
    rw [meter_eq hi hv]
    obtain ⟨l,r,l',r',hy,rfl,_⟩ := choice_iff.mp hi
    obtain ⟨ha,hb'⟩ := mem_inter.mp ((hy.common hb hs I v).mp hv)
    rw [(hy.a.resides hb hs I hf hj hu ha).eval (hy.d.resides hb hs I hf hk hw hb'),
      hy.common_card hb hs I]
    exact le_rfl
  rw [meter,sum_eq_zero fun i hi => ite_eq_right (fun hv => he ⟨i,hi,hv⟩)]
  exact strength_nn ..

theorem upper_meter (I : Type) [Fintype I] (hv : v ∈ b.indices) (hg : v ∉ b.guards L) :
    strength e I F c S T L j k v ≤ 𝒨 0 v := by
  by_cases he : ∃ a d : Strip X I (side n), Resides e F c S T L j false v a ∧
      Resides e F c S T L k true v d
  · obtain ⟨a,d,ha,hd⟩ := he
    rw [ha.eval hd]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hv,hv'⟩ := b.middle L (mem_range.mp hi) hg
    obtain ⟨l,r,h₁,hl,hr⟩ := enclosing hf hj (i := i) (by omega) (by omega)
    obtain ⟨l',r',h₂,hl',hr'⟩ := enclosing hf hk (i := i) (by omega) (by omega)
    obtain ⟨rfl,_⟩ := h₁.identify hb hs hl hr ha
    obtain ⟨rfl,_⟩ := h₂.identify hb hs hl' hr' hd
    have hh : Window b Φ j k l r l' r' := ⟨h₁,h₂,by omega⟩
    have hp : max l l' ∈ choices b Φ j k 0 := choice_iff.mpr ⟨_,_,_,_,hh,rfl,by omega⟩
    have hm := (hh.common hb hs I (b.slot i)).mpr (mem_inter.mpr ⟨ha.time,hd.time⟩)
    rw [meter_eq hp hm,hh.common_card hb hs I]
    exact le_rfl
  rw [strength,dite_eq_right he]
  exact meter_nn ..

theorem zero_meter (I : Type) [Fintype I] (hv : v ∈ b.indices) (hg : v ∉ b.guards L)
    (hu : constantPin b Φ j p) (hw : constantPin b Φ k q) (hn : ¬ (p = false ∧ q = true)) :
    strength e I F c S T L j k v = 0 := by
  rw [strength,dite_eq_right]
  rintro ⟨a,d,ha,hd⟩
  obtain ⟨_,_,_,_,hp⟩ := ha.read hb hs hf hj hv hg
  obtain ⟨_,_,_,_,hq⟩ := hd.read hb hs hf hk hv hg
  exact hn ⟨(hu _ _ hp).symm,(hw _ _ hq).symm⟩

end AH.Census.Group
