module

public import Pairing.FlatScreen

/-! # Read first and last occupation directly from the electronic pin values -/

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
local notation "π₀" => pinSlot X I

def flags (T : Record X (side n)) (A : B → Bin n) (φ : Node X I (side n) → ℝ)
    (b : B) (x : X) (p : Bool) := Detected T φ (A b) x p

def recorded (I : Type) [Fintype I] (T : Record X (side n)) (A : B → Bin n) :=
  flags T A (traceBits I T)

omit [Fintype B]
theorem flags_congr {ψ : Node X I (side n) → ℝ}
    (he : ∀ i p, i < (A b).len → T ((A b).stage i) = some (x,p) →
      φ (π₀ ((A b).stage i),x) = ψ (π₀ ((A b).stage i),x)) :
    flags T A φ b x = flags T A ψ b x := by
  funext q
  apply propext
  constructor <;> rintro ⟨i,hi,⟨p,hp⟩,hl,hn⟩
  · exact ⟨i,hi,⟨p,hp⟩,hl,fun h => hn ((he i p hi hp).trans h)⟩
  exact ⟨i,hi,⟨p,hp⟩,hl,fun h => hn ((he i p hi hp).symm.trans h)⟩

theorem flags_pinned (hc : sameClock T T') (hp : pinned I T' φ) :
    recorded I T' A = flags T A φ := by
  funext b x
  have he : flags T' A (traceBits I T') b x = flags T' A φ b x := by
    apply flags_congr
    intro i p _ hx
    have hi := (fine_some I T').mpr (show ∃ j, π₀ j = π₀ ((A b).stage i) ∧ T' j = some (x,p)
      from ⟨_,rfl,hx⟩)
    exact (pinned_trace _ _ _ hi).symm.trans (hp _ _ _ hi)
  exact he.trans (funext fun q => propext (detected_clock hc).symm)

theorem flags_paint (h : physical I T φ) :
    recorded I (paint I T φ) A = flags T A φ :=
  flags_pinned paint_clock (paint_pins h)

omit [Fintype X] [AddCommGroup X] in
theorem Observed.ends (ho : Observed T A x) (b : B) :
    (∃ i p, i < (A b).len ∧ T ((A b).stage i) = some (x,p) ∧ Lead T (A b) x i) ∧
    (∃ i p, i < (A b).len ∧ T ((A b).stage i) = some (x,p) ∧ Tail T (A b) x i) := by
  let W := (range (A b).len).filter fun i => ∃ p, T ((A b).stage i) = some (x,p)
  obtain ⟨i,q,hi,hq⟩ := ho b
  have hW : W.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,q,hq⟩⟩
  obtain ⟨h₁,p,hp⟩ := mem_filter.mp (min'_mem W hW)
  obtain ⟨h₂,r,hr⟩ := mem_filter.mp (max'_mem W hW)
  exact ⟨⟨_,p,mem_range.mp h₁,hp,fun k q hk hq =>
     min'_le W k (mem_filter.mpr ⟨mem_range.mpr hk,q,hq⟩)⟩,
     ⟨_,r,mem_range.mp h₂,hr,fun k q hk hq =>
     le_max' W k (mem_filter.mpr ⟨mem_range.mpr hk,q,hq⟩)⟩⟩

theorem SameAt.flat (h : SameAt T (A b) φ x) : ¬varies (flags T A φ b) x := by
  intro hn
  apply hn
  by_cases ho : ∃ i p, i < (A b).len ∧ T ((A b).stage i) = some (x,p)
  · have h' : Observed T (fun _ : Unit => A b) x := fun _ => ho
    obtain ⟨⟨i,p,hi,hp,hl⟩,⟨j,q,hj,hq,hr⟩⟩ := h'.ends ()
    exact (initial_signal hi hp hl).trans ((h i p hi hp j q hj hq) ▸ (final_signal hj hq hr).symm)
  constructor <;> rintro ⟨i,hi,⟨p,hp⟩,_⟩ <;> exact (ho ⟨i,p,hi,hp⟩).elim

end AH.Census.Group.Heat.Motion.Passage
