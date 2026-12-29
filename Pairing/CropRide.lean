module

public import Pairing.CropPath
public import Pairing.CropLetter
public import Pairing.HiveRead
public import Pairing.FarRows

/-! # An actual escape produces the required inspected program at any free rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Spectral Sweep.Beacon Heat Heat.Motion

variable {n l' m' : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : Unit → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V : Finset X} {A : Finset B} {R₀ q r C₀ : ℝ} {b d : B}
    {σ θ γ : ℝ} {x y : X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {o : Unit → X} {T : Record X (side n)}
local notation "Y" => dilate t U
local notation "𝓑" => Sight G Y₂ a₁ a₂ z₀ θ Z k' Z₁
local notation "𝓕" => Ready e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ z₀ k' a Z Z'
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b')
include z
local notation "𝒜" => display e I F c S D T L
local notation "Λ" => lines δ t U μ β T
local notation "u₁" => pinSlot X I a₁
local notation "w₁" => pinSlot X I a₂
open Collection

set_option maxHeartbeats 500000 in
theorem Survey.crop (hs : 𝓑) (ht : 𝓕 T)
    (hv : Collection.slack a₁ a₂ (Fintype.card X) z₁ z₂)
    (he : (D α₁).stop = (D b).first) (he' : (D d).stop = (D α₂).first)
    (hr : tripSeen e I F c S D L Y₂ b d x y T) :
    ∃ o, 𝓔 (repeatOne x) (repeatOne y) o T ∧ o.1 () b ≠ none ∧ o.1 () d ≠ none := by
  obtain ⟨j,k,hb,hd,h₁,h₂,rfl,rfl⟩ := hr
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,ht.prepared.clean.read⟩
  have hu := hb.guarded z.band g hd h₁ ht.early ht.late he he'
  have hf : Wick.Clock.filled Λ 𝒜 u₁ w₁ Y₂ :=
    fun τ x h h' hx => (ht.buffered.inside _ (hs.inner _ _ h h' hx)).2
  have hl : (𝒜 j).live = true := by
    obtain ⟨_,_,hh,_⟩ := hb
    rw [hh]; rfl
  obtain ⟨m,v,p,hv',hx,hy,hj,hk⟩ := hu.path g.tiled g.progress hf
    (by rw [fine_slot,ht.late.free]) (ht.early.apart g z.band ht.late ht.distinct)
    (ht.early.still_at z.band) (ht.late.still_at z.band) hl h₂
  let X₁ := repeatOne (𝒜 j).enters.2
  let X₂ := repeatOne (𝒜 k).leaves.2
  have hc := ht.far_slots hs hv X₁ X₂
    (fun _ => (h₂ j .refl h₁).1) (fun _ => (h₂ k h₁ .refl).2)
  obtain ⟨s,w,f,r,ho,hsp,_⟩ := encode_paths (x := X₁) g p hx z.band
  refine ⟨⟨s,w⟩,⟨hc,?_,m,v,f,r,ho,hsp,p,fun i => (hv' i).ends,hx,hy⟩,
    r.solo_letter g hb hj,r.solo_letter g hd hk⟩
  rintro ⟨τ,y'⟩ ⟨hu,hw,i',eq⟩
  change curve e I D (replay e δ D X₁ s) w (crew s) X₁ i' τ = y' at eq
  subst y'
  obtain ⟨a,ha,ha'⟩ := p.intervals i' τ hu (hw.trans (hv' i').ends.2.le)
  have hg := r.follows_all g p ho (x := X₁) hx i' a
  apply hs.inner _ _ hu hw
  rcases step_location hg ha ha' with h'|h'
  · exact h'.symm ▸ ((hv' i').stays a).1
  exact h'.symm ▸ ((hv' i').stays a).2

end AH.Census.Group
