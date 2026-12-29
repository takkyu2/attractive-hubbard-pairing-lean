module

public import Pairing.PatchStock

/-! # The reconstructed sums agree also on the extra legs at the edge of the region -/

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

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}
local notation "🅐" => (flowAt V)
local notation "🅑" => (flowAt V')

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}
local notation "🅡" => (LocalFlow δ T τ₀ τ₂ ψ W V)

variable {Zone : X → Prop}
local notation "🅥" => (fixedMoves δ T τ₀ τ₂ ψ Zone)
local notation "🅦" => (fixedStock δ T τ₀ τ₂ ψ Zone)
local notation "🅩" => (flowAt 🅥)

omit [AddCommGroup X] in
theorem flowAt.congr (hh : ∀ P, P.leg s → (P ∈ V ↔ P ∈ V')) : 🅐 s = 🅑 s := by
  have aux (F : Finset (Block X I n)) :
      flowAt F s = ∑ P ∈ F.filter (fun P => P.leg s), Pulse.incidence s P := by
    symm
    exact sum_subset (filter_subset ..) (fun _ hp hn => untouched
      (fun hl => hn (mem_filter.mpr ⟨hp,hl⟩)))
  have he : V.filter (fun P => P.leg s) = V'.filter (fun P => P.leg s) := by
    ext P
    simp only [mem_filter]
    exact and_congr_left (hh P)
  rw [aux,he,← aux]

theorem LocalFlow.restrict (h : 🅡) (hw : (fun x => ∀ y, Photo.adjacent δ x y → W y) s.site) (hs : s ∈ 🅦)
    (h₁ : ∀ P ∈ V, ∀ Q ∈ V, P.leg s → Q.leg s → P = Q) :
    ∀ P, P.leg s → (P ∈ 🅥 ↔ P ∈ V) := by
  intro P hl
  refine ⟨fun hp => h.read (fixedMoves.sign hp) hl hw,fun hp => ?_⟩
  rcases (mem_filter.mp hs).2 with ⟨hz,hx⟩|⟨Q,hq,hd⟩
  · exact mem_filter.mpr ⟨h.write hp hl hz hw,s,hl,hx⟩
  have he := h₁ P hp Q (h.read (fixedMoves.sign hq) hd hw) hl hd
  exact he.symm ▸ hq

theorem LocalFlow.balance (h : 🅡) (hw : (fun x => ∀ y, Photo.adjacent δ x y → W y) s.site) (hs : s ∈ 🅦)
    (h₁ : ∀ P ∈ V, ∀ Q ∈ V, P.leg s → Q.leg s → P = Q) :
    🅩 s = ψ s :=
  (flowAt.congr (h.restrict hw hs h₁)).trans
    (h.law _ (hw _ (.inl rfl)) (fixedStock.inside hs).1)

end AH.Census.Group.Heat.Motion.Passage
