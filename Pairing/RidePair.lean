module

public import Pairing.RideEmbed
public import Pairing.RideSupply

/-! # Two views of one occupied mark give the same word and an actual itinerary -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}
local notation "e₉" => (Parcel.home W)
local notation "c₉" => (fun _ : ↥W => ())
local notation "𝒜" => display e₉ I c₉ () S D T L
local notation "𝒢" => Scan e₉ δ c₉ () S D T K L h

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "𝓘" => itinerary δ S D T L

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}
local notation "𝓢" => (Survey e₉ δ c₉ S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
local notation "𝓓" => (Sight G Y a₁ a₂ v θ Z k' Z₁)
local notation "𝓕" => (Ready e₉ δ c₉ () S D t U μ β η K L h i G α₁ α₂ a₁ a₂ v k' a Z Z' T)
local notation "𝕔" => (confined e₉ I c₉ () S D L a₁ a₂ v Y x T)
local notation "𝓦" => (readWord e₉ δ c₉ () S D T L a₁ a₂)
local notation "𝓥" => (𝓦 v x)
local notation "𝕗" => (Heat.dest δ (𝓥 ∘ ω.first))
local notation "𝕖" => (Heat.dest δ (𝓥 ∘ ω.early))

variable {V' W₁ P₁ Q₁ : Type} [Fintype V'] [Fintype W₁] [Fintype P₁] [Fintype Q₁]
  {ω' : Heat.Windows V' W₁ P₁ Q₁ B}

set_option maxHeartbeats 600000 in
theorem Survey.pair (z : 𝓢) (s : 𝓓) (he : 𝓕) (hy : ∀ b ∈ Y, innerSite δ W b)
    (hx : x ∈ Y) (hc : 𝕔) (hv : MidClock ω D v) (hu : MidClock ω' D u)
    (hf : T u = none) (hl : a₁ < u) (hr : u ≤ a₂) :
    ∃ y b, 𝓘 u v y x ∧ 𝓦 u y = 𝓥 ∧
      b + 𝕖 + 𝕗 = x ∧ b + Heat.dest δ (𝓥 ∘ ω'.early) +
        Heat.dest δ (𝓥 ∘ ω'.first) = y := by
  let : Nonempty ↥W := ⟨⟨x,(hy x hx).1⟩⟩
  let q : Fin 1 ↪ X := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
  have hk : 1 ≤ Fintype.card X := Fintype.card_pos
  obtain ⟨h₀,z₁,z₂,hz,hf'⟩ := fix_faces s.gap (k := 1)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _).trans s.slack.le)
  have hq (j) : q j ∈ Y := hx
  have hh := he.clear s hk hf' q q hq hq
  obtain ⟨l,m,f,hp,ht⟩ := z.collect hh s.inner he.empty s.left s.right
    (q := q) hq (fun _ => hc)
  have g : 𝒢 := ⟨z.hd,z.band.fill.1,hh.1.clean.read⟩
  let r j := (𝒜 (Paths.start f j)).enters.2
  have hj (j) : (𝒜 (Paths.start f j)).enters.2 = r j := rfl
  obtain ⟨s',w',f',hm,ho,hsp,_⟩ := encode_paths g hp hj z.band
  obtain ⟨hi,hj'⟩ := ht 0
  obtain ⟨b,y,hb,hb'⟩ := meet_mark g z.band hp hj' hu hf hl hr
  have heq : 𝓥 = s' 0 := hm.read_word g hp ho hsp hj' hi
  refine ⟨y,r 0,(lift_marks g hy hj' hi b hb).back,
    (hm.read_word g hp ho hsp hb' hb).trans heq.symm,?_⟩
  rw [heq]
  exact ⟨hm.seed_site g hp ho hsp hj' hi ω z.band hv hj,
    hm.seed_site g hp ho hsp hb' hb ω' z.band hu hj⟩

end AH.Census.Group
