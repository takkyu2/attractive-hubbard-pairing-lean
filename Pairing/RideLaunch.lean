module

public import Pairing.RideFleet

/-! # Physical construction of the complete fleet in each successful display -/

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

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}
local notation "𝓢" => (Survey e₉ δ c₉ S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
local notation "𝓓" => (Sight G Y a₁ a₂ v θ Z k' Z₁)
local notation "𝓕" => (Ready e₉ δ c₉ () S D t U μ β η K L h i G α₁ α₂ a₁ a₂ v k' a Z Z' T)

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}
local notation "𝖉" => (roaming e₉ I c₉ () S D L a₁ a₂ Y₁ Y T)
local notation "𝖋" => (seated I W S D T L a₁ a₂ v Y)

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}

omit [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀] in
set_option maxHeartbeats 800000 in
theorem Survey.launch (z : 𝓢) (s : 𝓓) (he : 𝓕)
    (hm : MidClock ω D v) (hn : ¬𝖉) :
    Nonempty (Fleet δ W S D T K L h a₁ v a₂ Y₁ Y (Subtype.val : ↥𝖋 → X)) := by
  obtain ⟨l,m,f,hp,ht,hd⟩ := z.complete s he hm hn
  obtain ⟨g,hf⟩ := z.frame s he
  let x₁ j := (𝒜 (Paths.start f j)).enters.2
  have hj (j) : (𝒜 (Paths.start f j)).enters.2 = x₁ j := rfl
  obtain ⟨s',w',f',hm',ho,hsp,_⟩ := encode_paths g hp hj z.band
  refine ⟨⟨g,z.band,⟨pins_strict X I s.left,(pins_strict X I).monotone s.right⟩,
    ?_,l,m,f,x₁,s',w',f',hp,fun j => (ht j).1,fun j => (ht j).2,hd,hj,hm',ho,hsp⟩⟩
  intro τ y hl hr hy
  rw [carried_iff]
  exact (carried_iff ..).mp (hf _ _ hl hr hy)

end AH.Census.Group
