module

public import Pairing.BlankBand
public import Pairing.RoadSignal
public import Pairing.GuardData

/-! # Traffic observations on any record of the same clock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {n : ℕ} {I B X J : Type} [Fintype I] [Fintype B] [Fintype X] [AddCommGroup X]
    {δ : I → X} {A : B → Bin n} {T : Record X (side n)}
    {φ : Node X I (side n) → ℝ} {S : Finset (Coord n)} {L : ℕ} {b b' : B}
    {u : Fin (side n)} {i i' k : ℕ} {p q : Bool} {x y : X} {V W : X → Prop}
    {base : Finset (Block X I n)}

variable {T' : Record X (side n)} {b₀ : Bin n} {f : B → X → ℝ}
variable (hc : sameClock T T')
include hc
omit [Fintype X] [Fintype B] [AddCommGroup X] in
theorem Lead.transport (hl : Lead T b₀ x i) : Lead T' b₀ x i := by
  intro l q hg he
  obtain ⟨u,hu⟩ := (hc _ _).mpr ⟨q,he⟩
  exact hl l u hg hu

omit [Fintype X] [Fintype B] [AddCommGroup X] in
theorem Tail.transport (hl : Tail T b₀ x i) : Tail T' b₀ x i := by
  intro l q hg he
  obtain ⟨u,hu⟩ := (hc _ _).mpr ⟨q,he⟩
  exact hl l u hg hu

omit [Fintype B] in
theorem Samples.transport (hs : Samples T A φ f) : Samples T' A φ f := by
  intro b i y q hi hp hl
  obtain ⟨q',hp'⟩ := (hc _ _).mpr ⟨q,hp⟩
  exact hs b i y q' hi hp' (Lead.transport hc.swap hl)

omit [Fintype X] [Fintype B] [AddCommGroup X] in
theorem Observed.transport (ho : Observed T A x) : Observed T' A x := by
  intro b
  obtain ⟨i,p,hi,hp⟩ := ho b
  obtain ⟨p',hp'⟩ := (hc _ _).mp ⟨p,hp⟩
  exact ⟨i,p',hi,hp'⟩

omit [Fintype B] in
theorem detected_clock : Detected T φ b₀ x p ↔ Detected T' φ b₀ x p := by
  have hl : Lead T b₀ x = Lead T' b₀ x := by
    funext k; exact propext ⟨Lead.transport hc,Lead.transport hc.swap⟩
  have ht : Tail T b₀ x = Tail T' b₀ x := by
    funext k; exact propext ⟨Tail.transport hc,Tail.transport hc.swap⟩
  simp only [Detected,Signal,hc _ _,hl,ht]

theorem same_road : Road δ T A φ base V = Road δ T' A φ base V := by
  simp only [Road,detected_clock hc,Disturbed,Touches,hc.same_track]

end AH.Census.Group.Heat.Motion.Passage
