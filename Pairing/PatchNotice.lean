module

public import Pairing.BlankRoad
public import Pairing.WipeRoad
public import Pairing.RoadCover
public import Pairing.PatchRead

/-! # Pin continuity and detection of moving neighbors under local equality on a common clock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}

variable {φ' : Node X I (side n) → ℝ}
local notation "🆋" => (fun y => Photo.adjacent δ x y)
local notation "🆌" => (flags T A φ)
local notation "🆍" => (flags T' A φ')

def AtSite (δ : I → X) (T : Record X (side n)) (A : B → Bin n)
    (φ : Node X I (side n) → ℝ) (V : Finset (Block X I n)) (x : X) :=
  ContinuousPin T A φ (fun y => y = x) ∧ Exposed δ T A φ V (fun y => y = x)

local notation "🆏" => (AtSite δ T A φ V x)

local notation "🅪" => (AtSite δ T' A φ' V' x)

theorem AtSite.transport (h : 🆏) (hc : sameClock T T')
    (he : ∀ y, 🆋 y → (fun y => ∀ u p, T u = some (y,p) → φ (π₀ u,y) = φ' (π₀ u,y)) y)
    (hb : ∀ P ∈ V', ∀ s, P.leg s → 🆋 s.site → P ∈ V) : 🅪 := by
  have hf (b) (y) (hy : 🆋 y) : 🆌 b y = 🆍 b y := by
    have hm : 🆌 b y = flags T A φ' b y :=
      flags_congr fun _ p _ hp => he y hy _ p hp
    rw [hm]
    funext p
    exact propext (detected_clock hc)
  constructor
  · intro b u y p hy hl hr hp hn
    change y = x at hy
    subst y
    obtain ⟨q,hq⟩ := (hc _ x).mpr ⟨p,by simpa only [atPin,fine_slot] using hp⟩
    have hq' : atPin (finePins I T) (π₀ u) x q := (fine_some I T).mpr ⟨u,rfl,hq⟩
    have hh : 🆌 b x false ∨ 🆌 b x true :=
      h.1 b u x q rfl hl hr hq' (fun hv => hn ((he x (.inl rfl) u q hq).symm.trans hv))
    rw [hf _ _ (.inl rfl)] at hh
    exact hh
  rintro b hn y hy ⟨P,hp,ht,s,hl,ha⟩
  change y = x at hy
  subst y
  simp only [Touches,← hc.same_track] at ht
  obtain ⟨y,hy,hv⟩ := h.2 b hn x rfl ⟨P,hb P hp s hl ha,ht,s,hl,ha⟩
  exact ⟨y,hy,by unfold varies; rw [← hf _ _ hy]; exact hv⟩

theorem AtSite.collect (h : ∀ x, W x → AtSite δ T A φ V x) :
    ContinuousPin T A φ W ∧ Exposed δ T A φ V W :=
  ⟨fun b u x p hx => (h _ hx).1 b u x p rfl,fun b hn x hx => (h _ hx).2 b hn x rfl⟩

end AH.Census.Group.Heat.Motion.Passage
