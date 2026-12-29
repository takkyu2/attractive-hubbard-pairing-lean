module

public import Pairing.ReadUnique
public import Pairing.GuardPack
public import Pairing.StreamOpen

/-! # Recognizable physical moves and their subslots -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {T T' : Record X (side n)} {b : Bin n} {S : Finset (Coord n)}
    {K L h i l r : ℕ} {p : Bool} {e : J ↪ X} {j k : J} {x y : X}
    {P : Block X I n}

open Heat.Motion Heat.Motion.Passage
variable [Fintype B] {A : B → Bin n} {w w' : Word B I} {z : Slots A w}
    {z' : Slots A w'} {u : Fin (side n)} {a₀ : B}

open Pulse
variable {P' : Block X I n} {G₀ : Finset (Strip X I (side n))}
    {V : Finset (Block X I n)} {t β : ℝ}

structure Token (δ : I → X) (T : Record X (side n)) (b : Bin n)
    (P : Block X I n) : Prop where
  active : openHop δ T P
  valid : P.valid (finePins I T)
  early : begins b P
  late : ∀ s, P.leg s → ∃ u, Wire.zIndex n u ∈ b.indices ∧ pinSlot X I u = s.hi
  edge : nextTo δ P.upper.site P.lower.site

def SignedSteps (A : B → Bin n) (δ : I → X) (T : Record X (side n))
    (x : X) (w : Word B I) (z : Slots A w) :=
  ∀ b (hb : w b ≠ none), ∃ q, Token δ T (A b) q ∧ q.lower.site = beforeBin A δ x w b ∧
    q.upper.site = beforeBin A δ x w b + direction δ (w b) ∧
    max q.upper.lo.val q.lower.lo.val = (pinSlot X I ((A b).stage (z ⟨b,hb⟩))).val

def Identifies (δ : I → X) (T : Record X (side n)) (b : Bin n) (x : X) :=
  ∀ q q', Token δ T b q → Token δ T b q' → q.lower.site = x → q'.lower.site = x → q = q'

theorem Token.pack (ha : Token δ T b P) (hs : b.indices ⊆ S)
    (hc : sameClock T' T) (hg : ∀ s ∈ G₀, uncolored I T' s)
    (hx : ∀ y, Photo.adjacent δ P.lower.site y → encloses G₀ S y) :
    ∀ s, P.leg s → s ∈ G₀ := by
  intro s he
  obtain ⟨u,hu,hp⟩ := ha.late s he
  have hd := ha.edge
  obtain ⟨d,f,hP,_⟩ := ha.active
  have hh := ha.valid
  rw [hP] at he hd hh hx
  have hv : uncolored I T s ∧ Photo.adjacent δ f.site s.site := by
    rcases he with rfl|rfl
    · exact ⟨⟨_,_,hh.1⟩,.inr (Photo.reverse hd)⟩
    exact ⟨⟨_,_,hh.2.1⟩,.inl rfl⟩
  have hh' : Pulse.shows I T' s (pinSlot X I u,s.site) := by
    refine ⟨hv.1.copy hc.swap,holds_iff.mpr ⟨rfl,?_⟩⟩
    change s.lo < pinSlot X I u ∧ pinSlot X I u ≤ s.hi
    rw [hp]
    exact ⟨s.lt,le_rfl⟩
  exact (hh'.iff hg).mp (hx _ hv.2 u (hs hu))

theorem SignedSteps.copied [Nonempty J] {a : Dial n X J}
    (hc : copy a A δ T S t β x w z V)
    (hv : ∀ q ∈ V, q.valid (finePins I T))
    (ho : ∀ q ∈ V, openHop δ T q) : SignedSteps A δ T x w z := by
  obtain ⟨_,hl,hx,hw,g,hg,rfl⟩ := hc
  intro b hb
  let l₀ : Steps w := ⟨b,hb⟩
  have hq := mem_image_of_mem g (mem_univ l₀)
  have hm := (hg l₀).same (hl.sub _) hx
  refine ⟨g l₀,⟨ho _ hq,hv _ hq,hm.start,fun _ => end_pin hm,?_⟩,
    hg.pre hw l₀,hg.post hw l₀,hm.order⟩
  have hf : (g l₀).upper.site = _ := hm.sites.2
  have he : (g l₀).lower.site = _ := hm.sites.1
  rw [hf,he]
  exact adjacent_hop (T := a.T) (S := S) (h := a.h) (t := t) (β := β) hw l₀

end AH.Census.Group
