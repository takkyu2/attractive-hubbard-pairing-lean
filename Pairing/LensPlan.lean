module

public import Pairing.SiteLens
public import Pairing.WipeFare
public import Pairing.WindowRules
public import Pairing.CorridorNear
public import Pairing.VisitTable

/-! # Endpoint windows suffice for all side tests and views with positive row weight -/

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
local notation "𝖏" => (π ∘ Rules.x R)
local notation "𝖐" => (Dial.e (Rules.a R i l))
local notation "𝖑" => (Dial.e (Rules.a' R i l))
local notation "𝖒" => (Prod.fst (Prod.snd (Prod.snd (Sigma.fst v))))
local notation "𝖓" => (Prod.snd (Prod.snd (Prod.snd (Sigma.fst v))))
local notation "𝖔" => (Prod.fst (Prod.snd (Sigma.fst v)))
local notation "𝖕" => (Table.weight 𝖌 i l v ≠ 0)
local notation "𝖖" => (Viewing 𝖐 δ T φ S₇ A π (Rules.dist R) 𝖏 𝖎 𝖍 K₇ L₇ R₇ t U β (Rules.ν R) η E (Rules.x R i) 𝖒)
local notation "𝖗" => (Viewing 𝖑 δ T φ S₈ A' π (Rules.dist R) 𝖏 𝖎 𝖍 K₇ L₇ R₇ t U β (Rules.ν R) η E 𝖔 𝖓)
local notation "𝖘" => (SideTest δ T S₇ A (Rules.early R) G₇ L₇ t U β η (Rules.a R i l) (Rules.x R i) 𝖒)
local notation "𝖙" => (SideTest δ T S₈ A' (Rules.late R) G₇ L₇ t U β η (Rules.a' R i l) 𝖔 𝖓)

structure LensPlan (R : Rules g A A' ι Y J J' Ω) (T : Record X (side n))
    (S₁ S₂ : Finset (Coord n)) (L₀ : ℕ) (φ : Node X I (side n) → ℝ)
    (base : Finset (Block X I n)) (Zone : X → Prop) (G : Finset (Strip X I (side n)))
    (π : X → Ω) (r K R₀ h : ℕ) (t U β η E : ℝ) (m : ℕ) (σ D H : ℝ) : Prop where
  roads : RoadTests R T S₁ S₂ L₀ φ base Zone σ D H
  map : R.Map π σ D H r
  front : ∀ i l, R.a i l = scanDial (R.a i l).e S₁ T t β h ∧
    SiteLens g A R.u S₁ T φ π R.dist (π ∘ R.x) (2*r) (2*Rules.moves I m σ)
      K L₀ R₀ h t U β R.ν η E m σ D H (R.x i) (R.a i l).e
  rear : ∀ i l, R.a' i l = scanDial (R.a' i l).e S₂ T t β h ∧
    SiteLens g A' R.u' S₂ T φ π R.dist (π ∘ R.x) (2*r) (2*Rules.moves I m σ)
      K L₀ R₀ h t U β R.ν η E m σ D H (R.y l.y) (R.a' i l).e
  cover : ∀ x, Zone x → encloses G S₁ x ∧ encloses G S₂ x
  gap : GapScales (dt (side n)*(β*U/2)) (dilate t U) L₀ h
  span : (∑ b, R.u b) ≤ 4*σ^2
  span' : (∑ b, R.u' b) ≤ 4*σ^2
  durations : ∀ b, R.u b = duration (A b).indices (β*scale t U)
  durations' : ∀ b, R.u' b = duration (A' b).indices (β*scale t U)

local notation "𝖛" => (LensPlan R T S₇ S₈ L₇ φ base Zone G₇ π r₇ K₇ R₇ h₇ t U β η E m σ D H)

omit [Fintype Y] in
theorem LensPlan.side (h : 𝖛) (hv : 𝖕) : (𝖘 ∧ 𝖖) ∧ (𝖙 ∧ 𝖗) := by
  obtain ⟨_,ha,hb,_⟩ := R.paid hv
  obtain ⟨hl,hu⟩ := h.front i l
  obtain ⟨hr,hw⟩ := h.rear i l
  have hx : inBox g (D*σ) (𝖔-R.y l.y) := by
    have he : dest δ 𝖓 = R.y l.y - 𝖔 := (Table.supported 𝖌 hv).2.2.2
    rw [← neg_sub,← he]
    exact (solo.last g hb.1).neg g
  constructor
  · rw [hl] at ha ⊢
    exact hu.tests h.gap R.time h.roads.pos (still g h.roads.scale _) ha
      (fun _ hy => (h.cover _ (h.roads.left i _ hy)).1)
  rw [hr] at hb ⊢
  exact hw.tests h.gap R.time' h.roads.pos' hx hb
    (fun _ hy => (h.cover _ (h.roads.right l.y _ hy)).2)

end Passage
end AH.Census.Group.Heat.Motion
