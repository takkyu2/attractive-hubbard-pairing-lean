module

public import Pairing.FlatSpan
public import Pairing.StreamOpen

/-! # Interior changes of the initial field have an incident fixed move -/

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
local notation "𝒮" => Sweep.Panel.track T

variable [Fintype ι] [Fintype Y]

omit [AddCommGroup X] in
theorem InitialLaw.contributes (h : InitialLaw G base ports φ)
    (hs : s ∈ G) (hn : gradient φ s ≠ 0)
    (hl : ∀ i, s ≠ ports.early i) (hr : ∀ j, s ≠ ports.late j) :
    ∃ z ∈ base, z.leg s := by
  by_contra! he
  have hz : (∑ z ∈ base, Pulse.incidence s z) = 0 := sum_eq_zero fun z hz => untouched (he z hz)
  apply hn
  simp [h s hs,hz,Pulse.unit,hl,hr]

theorem InitialLaw.interior (h : InitialLaw G base ports φ)
    (hg : Sockets I T ports (terminals I α γ mid τ₀ τ₁ τ₂))
    (hs : s ∈ G) (hn : gradient φ s ≠ 0)
    (hl : τ₀ ≤ s.lo) (hr : s.hi < τ₂) : ∃ z ∈ base, z.leg s := by
  apply h.contributes hs hn
  · intro i hi
    have ht : (ports.early i).lo < τ₀ := (holds_iff.mp (hg.early i).2).2.1
    exact ht.not_ge (hi ▸ hl)
  intro j hj
  have ht : τ₂ ≤ (ports.late j).hi := (holds_iff.mp (hg.late j).2).2.2
  exact hr.not_ge (hj.symm ▸ ht)

omit [Fintype ι] [Fintype Y] in
theorem Fixed.track_exists (h : Fixed δ T t U μ β G base ports L)
    (hd : Simple δ) (hs : s ∈ G) {z : Block X I n} (hz : z ∈ base)
    (he : z.leg s) : ∃ v, v ∈ 𝒮 s := by
  have hm : z ∈ Pulse.trim G base := trim_mem.mpr ⟨hz,s,hs,he⟩
  obtain ⟨hc,hn⟩ := h.known z hm
  obtain ⟨a,b,rfl,_,hh⟩ := hc.hop hd hn (h.rate _ hm)
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp
    (show ¬Disjoint (𝒮 a) (𝒮 b) from fun h => hh (.inl h))
  rcases he with rfl|rfl
  · exact ⟨_,hi⟩
  exact ⟨_,hj⟩

end AH.Census.Group.Heat.Motion.Passage
