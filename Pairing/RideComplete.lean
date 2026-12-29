module

public import Pairing.RideSeated

/-! # Disjoint background paths covering every local live step -/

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
local notation "𝒟" => Deck e₉ I c₉ () S D T L

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}
local notation "t₀" => pinSlot X I

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}
local notation "𝓣" => (TraceTo 𝒜 (t₀ a₁) (t₀ a₂) Y)

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}
local notation "𝓢" => (Survey e₉ δ c₉ S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
local notation "𝓓" => (Sight G Y a₁ a₂ v θ Z k' Z₁)
local notation "𝓕" => (Ready e₉ δ c₉ () S D t U μ β η K L h i G α₁ α₂ a₁ a₂ v k' a Z Z' T)

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}
local notation "𝖆" => (t₀ a₁)
local notation "𝖇" => (t₀ a₂)
local notation "𝖈" => (t₀ v)
local notation "𝖉" => (roaming e₉ I c₉ () S D L a₁ a₂ Y₁ Y T)
local notation "𝖋" => (seated I W S D T L a₁ a₂ v Y)
local notation "𝖍" => (seedAt 𝒜 𝖈)
local notation "𝖑" => (Paths 𝒜 𝖆)
local notation "𝖓" => (Function.Embedding.subtype (fun x => x ∈ 𝖋))

def coversLive {d : Type} {N : ℕ} {m : ι → ℕ} (A : d → Placed N X)
    (u w : Fin (N+1)) (Y₁ : Finset X) (f : ∀ j, Fin (m j+2) → d) :=
  ∀ i, during A u w i → (A i).live = true → (A i).enters.2 ∈ Y₁ →
    (A i).leaves.2 ∈ Y₁ → ∃ j a, f j a = i

omit [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀] in
set_option maxHeartbeats 800000 in
theorem Survey.complete (z : 𝓢) (s : 𝓓) (he : 𝓕)
    (hm : MidClock ω D v) (hn : ¬𝖉) :
    ∃ (l : ↥𝖋 → 𝒟) (m : ↥𝖋 → ℕ) (f : ∀ j, Fin (m j+2) → 𝒟),
      𝖑 m f ∧ (∀ j, 𝖍 j.val (l j) ∧ 𝓣 (l j) (m j) (f j)) ∧
      coversLive 𝒜 𝖆 𝖇 Y₁ (m := m) f := by
  obtain ⟨g,hf⟩ := z.frame s he
  let q₁ : ↥𝖋 ↪ X := 𝖓
  have hc (j : ↥𝖋) := seated_iff.mp j.property
  have gg := g.tiled (t := t) (U := U) (μ := μ) (β := β)
  obtain ⟨l,m,f,hp,ht⟩ := through_seeds g.tiled g.progress hf
    (by rw [fine_slot,he.empty]) (by rw [fine_slot,he.late.free])
    (he.early.apart g z.band he.late he.distinct) (he.early.still_at z.band)
    (he.late.still_at z.band) (pins_strict X I s.left) ((pins_strict X I).monotone s.right)
    (z := q₁) (fun j => (hc j).1) (fun j => (hc j).2.1) (fun j => (hc j).2.2)
  refine ⟨l,m,f,hp,ht,?_⟩
  intro i hd hi ha hb
  obtain ⟨x,hx,k,hk,hik⟩ := z.locate_ride s he hm hn hd hi ha hb
  let j : ↥𝖋 := ⟨x,hx⟩
  have hj : l j = k := (ht j).1.only gg hk
  refine ⟨j,((ht j).2.visits gg g.progress).mpr ⟨?_,hd⟩⟩
  rw [hj]
  exact hik.symm

end AH.Census.Group
