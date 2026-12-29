module

public import Pairing.ReadMeter
public import Pairing.Catalog
public import Pairing.IsolateCut

/-! # Lengths and separation at stationary sections of the observed clock -/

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
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L

variable [Fintype B] {i i' : B} {a a' z : Fin (side n)} {s d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
local notation "t₁" => (Sweep.tick (Sweep.width X I))

structure Station (e : J ↪ X) (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (i : B) (a : Fin (side n)) : Prop where
  site : Wire.zIndex n a ∈ (D i).indices
  center : Wire.zIndex n a ∉ (D i).guards L
  free : T a = none
  still : stays F c (D i) (projected e S T)

def localSpan (T : Record X (side n)) (b : Bin n) (L : ℕ) (s : Strip X I (side n)) :=
  (∀ v ∈ track T s, Wire.zIndex n v ∈ b.indices) ∧ (track T s).card ≤ 2*L

def spare (T : Record X (side n)) (a z : Fin (side n)) :=
  a ≤ z ∧ ∀ q, a < q → q ≤ z → T q = none

omit [Fintype B] in
theorem through (hs : s.BoundedBy Φ₀ p p)
    (hl : s.lo ≤ t₀ a) (hr : t₀ a < s.hi) (hz : spare T a z) :
    ∃ j, s.pos j = (t₁ z,s.site) := by
  obtain ⟨q,hq,hq'⟩ := (fine_some I T).mp hs.last
  have hq₀ : a < q := (pins_strict X I).lt_iff_lt.mp (hr.trans_eq hq.symm)
  have hq₁ : z < q := lt_of_not_ge fun h => by rw [hz.2 q hq₀ h] at hq'; contradiction
  have hh : t₀ a < t₁ z := by
    apply stamp_lt.mpr
    exact hz.1.eq_or_lt.elim (fun h => .inr ⟨h,Fin.castSucc_lt_last _⟩) Or.inl
  obtain ⟨j,hj⟩ := (s.pos_iff _).mpr
    ⟨hl.trans_lt hh,(show t₁ z < t₀ q from stamp_lt.mpr (.inl hq₁)).le.trans_eq hq⟩
  exact ⟨j,Prod.ext hj rfl⟩

variable (g : Scan e δ F c S D T K L h) (r : Station e F c S D T L i a)
include g r

theorem Station.brief (hb : Straight (D i)) (hs : s.BoundedBy Φ₀ p p)
    (ha : allowed e F c S T L s) (hl : s.lo ≤ t₀ a) (hr : t₀ a < s.hi) :
    localSpan T (D i) L s := by
  obtain ⟨j,hj,hj'⟩ := ha.1
  have hh : Resides e F c S T L j p (Wire.zIndex n a) s := by
    refine ⟨hs,ha,hj'.symm,?_⟩
    rw [Equiv.symm_apply_apply]
    obtain ⟨q,hq,hq'⟩ := (fine_some I T).mp hs.last
    have hq₀ := (pins_strict X I).lt_iff_lt.mp (hr.trans_eq hq.symm)
    have hl' : s.lo < t₀ a := lt_of_le_of_ne hl fun he => by
      have hf : Φ₀ s.lo = some (s.site,p) := hs.first
      rw [he,fine_slot,r.free] at hf
      contradiction
    have hm : t₀ a ≤ gateSlot a (.inr (e j) : Index X I) := by
      apply le_of_not_gt
      rw [gateSlot,pinSlot,stamp_lt]
      simp only [lt_self_iff_false,true_and,false_or]
      change ¬ _ < (0:ℕ)
      omega
    exact (Panel.active hs (.inr (e j))).mpr ⟨r.free,hl'.trans_le hm,
      (stamp_lt.mpr (Or.inl hq₀)).trans_eq hq⟩
  obtain ⟨l,q,hi,rfl,_⟩ := hh.read hb (g.layout.sub i) (g.read.pins i) hj r.site r.center
  exact ⟨fun _ hu => hi.admitted I hb (g.layout.sub i) hu,
    hi.area I hb (g.layout.sub i) (g.read.pins i) hj⟩

theorem Station.exclude (hs : localSpan T (D i) L s) {k : B} {q : Bool}
    (hd : Tagged e F c S T (D k) q d) : Disjoint (track T s) (track T d) := by
  have hn : i ≠ k := by rintro rfl; exact hd.changes r.still
  exact disjoint_left.mpr fun _ hu hv =>
    disjoint_left.mp (g.layout.dis i k hn) (hs.1 _ hu) (hd.inside (g.layout.sub k) hv)

end AH.Census.Group
