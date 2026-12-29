module

public import Pairing.LensPlan
public import Pairing.MenuScan
public import Pairing.RoadRead

/-! # Table tests, sampling and key calibration from independent endpoint windows -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}

open Table.Recorder Pulse
variable [Fintype J] [Fintype ι] {K₇ L₇ R₇ r₇ h₇ : ℕ} {t U β ν E : ℝ}
  {π : X → Ω} {ρ : Ω → Ω → ℕ} {home : ι → Ω} {S₇ S₈ : Finset (Coord n)}
  {w₇ : Word B I} {z : X} {j₇ : J ↪ X} {G₇ : Finset (Strip X I (side n))}
  {φ : Node X I (side n) → ℝ}

open Wick.Clock.ArrayCore
variable [Fintype J'] [Fintype Y] {μ : ℝ} {base : Finset (Block X I n)} {Zone : X → Prop}
    {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)} {ports : Socket ι Y (Strip X I (side n))}
local notation "𝖌" => (Rules.table R m σ D H η)
local notation "𝖍" => (2*Rules.moves I m σ)
local notation "𝖎" => (2*r₇)
local notation "𝖛" => (LensPlan R T S₇ S₈ L₇ φ base Zone G₇ π r₇ K₇ R₇ h₇ t U β η E m σ D H)
local notation "𝖜" => (CheckedFields 𝖌 T S₇ S₈ φ π (Rules.dist R) 𝖎 𝖍 K₇ L₇ R₇ t U β η E)
local notation "𝖝" => (ChecksOn 𝖌 T S₇ S₈ L₇ τ₀ τ₁ τ₂ (Rules.early R) (Rules.late R) G₇ base ports φ t U μ β η)
local notation "𝖞" => (Strips T A A' S₇ S₈ L₇ τ₀ τ₁ τ₂ (Rules.x R) (Rules.y R) (Rules.mid R) ports)
local notation "𝖟" => (Surroundings δ T A A' (Rules.early R) (Rules.late R) φ base)

omit [Fintype Y] in
theorem lens_fields (h : 𝖛) : 𝖜 := by
  refine ⟨h.map.bounded h.roads.pos h.roads.pos' h.span h.span',?_,?_,h.durations,h.durations',
    fun _ _ _ hv => (h.side hv).1.2,fun _ _ _ hv => (h.side hv).2.2,
    fun _ _ _ hv => R.grade h.span h.span' hv⟩
  · change Samples T A φ (R.early.field (first A))
    rw [h.roads.early]
    exact Road.samples h.roads.front h.roads.bits
  change Samples T A' φ (R.late.field (first A'))
  rw [h.roads.late]
  exact Road.samples h.roads.rear h.roads.bits

theorem lens_checks (h : 𝖛) (ha : 𝖞) (hb : 𝖟) (hc : Fixed δ T t U μ β G₇ base ports L₇)
    (hd : InitialLaw G₇ base ports φ) (hs : ∀ z, ¬Photo.adjacent δ (R.mid (!z)) (R.mid z))
    (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β) (hη : 0 < η) (he : η ≤ 1/2)
    (hf : 12/(dilate t U)^99 ≤ 1) : 𝖝 :=
  ⟨ha,hb,hc,hd,hs,h.map.short h.roads.pos h.roads.pos',h.roads.simple,ht,hu,hβ,hη,he,hf,
    fun _ _ _ hv => (h.side hv).1.1,fun _ _ _ hv => (h.side hv).2.1⟩

omit [Fintype Y] in
theorem lens_calibrated (h : 𝖛) {allow : X → X → Option Bool → Prop}
    (hp : ∀ i l, allow (R.x i) (R.y l.y) l.s ↔ R.board.permit i l) :
    RouteMenu.Matches (fullMenu A A' S₇ S₈ T R.mid R.u R.u' t β h₇ allow) R m σ D H η := by
  refine fullMenu.matches (T := T) (fun _ _ => Iff.rfl) h.roads.front.fill.1 h.roads.rear.fill.1
    h.roads.pos h.roads.pos' h.roads.scale ?_ ?_ hp
  · exact fun i l => ⟨_,(h.front i l).1,fun _ hy => (h.front i l).2.full hy⟩
  exact fun i l => ⟨_,(h.rear i l).1,fun _ hy => (h.rear i l).2.full hy⟩

end Passage
end AH.Census.Group.Heat.Motion
