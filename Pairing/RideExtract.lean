module

public import Pairing.RideWord
public import Pairing.WalkCapture
public import Pairing.DeepEdge

/-! # From true occupied marks to a jointly erasable program, including the empty list -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Λ" => lines δ t U μ β T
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

variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (ω : Heat.Windows V W P Q B)

open Sweep.Beacon
variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
  {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}
  {z₁ z₂ : ι → Fin (side n)} {q : ι ↪ X}
local notation "χ" => (fence (n := n) (I := I) Z k')
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "𝒞" => clearing e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "ℛ" => readWord e δ F c S D T L a₁ a₂ z₀
local notation "τ₀" => (t₀ z₀)

def confined (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (L : ℕ) (a₁ a₂ z₀ : Fin (side n))
    (Y : Finset X) (x : X) (T : Record X (side n)) :=
  let A := display e I F c S D T L
  onSpan (finePins I T) (pinSlot X I z₀) x ∧
    ∀ j, seedAt A (pinSlot X I z₀) x j → enclosed A (pinSlot X I a₁) (pinSlot X I a₂) Y j

local notation "𝓚" => confined e I F c S D L a₁ a₂ z₀ Y

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
include z

omit [Fintype ι] [Nonempty J] in
theorem Survey.collect
    (ha : 𝒞 q q T) (hf : ∀ τ x, u₁ < τ → τ ≤ w₁ → x ∈ Y → χ (τ,x) = 0)
    (hv : T z₀ = none) (hl : a₁ < z₀) (hr : z₀ ≤ a₂)
    (hz : ∀ j, q j ∈ Y) (hc : ∀ j, 𝓚 (q j) T) :
    ∃ (l : ι → 𝒟) (m : ι → ℕ) (v : ∀ j, Fin (m j+2) → 𝒟),
      Paths 𝒜 u₁ m v ∧ ∀ j, seedAt 𝒜 τ₀ (q j) (l j) ∧
        TraceTo 𝒜 u₁ w₁ Y (l j) (m j) (v j) := by
  obtain ⟨h₀,h₁,_,_,_,hL,hR,hn,_⟩ := ha
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,h₀.clean.read⟩
  have he : Wick.Clock.filled Λ 𝒜 u₁ w₁ Y :=
    fun τ x h h' hx => (h₁.inside _ (hf _ _ h h' hx)).2
  exact through_seeds g.tiled g.progress he (by rw [fine_slot,hv]) (by rw [fine_slot,hR.free])
    (hL.apart g z.band hR hn) (hL.still_at z.band) (hR.still_at z.band)
    (pins_strict X I hl) ((pins_strict X I).monotone hr) hz
    (fun j => (hc j).1) (fun j => (hc j).2)

set_option maxHeartbeats 500000 in
theorem Survey.extract (hm : MidClock ω D z₀)
    (ha : ∀ x y : ι → X, (∀ j, x j ∈ Y) → (∀ j, y j ∈ Y) → 𝒞 x y T)
    (hf : ∀ τ x, u₁ < τ → τ ≤ w₁ → x ∈ Y → χ (τ,x) = 0)
    (hv : T z₀ = none) (hl : a₁ < z₀) (hr : z₀ ≤ a₂)
    (hz : ∀ j, q j ∈ Y) (hc : ∀ j, 𝓚 (q j) T) :
    ∃ x y b, 𝓔 x y b T ∧ ∀ j, ℛ (q j) = b.1 j ∧
      x j + Heat.dest δ (b.1 j ∘ ω.early) + Heat.dest δ (b.1 j ∘ ω.first) = q j := by
  obtain ⟨l,m,v,p,hs⟩ := z.collect (ha q q hz hz) hf hv hl hr hz hc
  let x j := (𝒜 (Paths.start v j)).enters.2
  let y j := (𝒜 (Paths.finish v j)).leaves.2
  have ha' := ha x y (fun j => ((hs j).2.stays 0).1)
    (fun j => ((hs j).2.stays (Fin.last _)).2)
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,ha'.1.clean.read⟩
  have hx (j) : (𝒜 (Paths.start v j)).enters.2 = x j := rfl
  obtain ⟨s,w,f,r,ho,hsp,_⟩ := encode_paths g p hx z.band
  refine ⟨x,y,⟨s,w⟩,⟨ha',?_,m,v,f,r,ho,hsp,p,fun j => (hs j).2.ends,hx,fun _ => rfl⟩,?_⟩
  · rintro ⟨τ,y'⟩ ⟨h₁,h₂,j,he'⟩
    change curve e I D (replay e δ D x s) w (crew s) x j τ = y' at he'
    subst y'
    obtain ⟨b,hb,hb'⟩ := p.intervals j τ h₁ (h₂.trans (hs j).2.ends.2.le)
    have hg := r.follows_all g p ho hx j b
    apply hf _ _ h₁ h₂
    rcases step_location hg hb hb' with h'|h'
    · exact h'.symm ▸ ((hs j).2.stays b).1
    exact h'.symm ▸ ((hs j).2.stays b).2
  intro j
  exact ⟨r.read_word g p ho hsp (hs j).2 (hs j).1,
    r.seed_site g p ho hsp (hs j).2 (hs j).1 ω z.band hm hx⟩

end AH.Census.Group
