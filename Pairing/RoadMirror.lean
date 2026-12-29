module

public import Pairing.PatchNotice
public import Pairing.RoadReflect

/-! # Reflect the remaining trajectories after replacing local readings and restricting walls -/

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

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}

variable {φ' : Node X I (side n) → ℝ} {q₀ : ι → Word B I}

def MirrorsAt (δ : I → X) (T : Record X (side n)) (φ φ' : Node X I (side n) → ℝ)
    (V V' : Finset (Block X I n)) (x : X) : Prop :=
  (∀ u p, T u = some (x,p) → φ (pinSlot X I u,x) = φ' (pinSlot X I u,x)) ∧
    ∀ P ∈ V', ∀ s, P.leg s → Photo.adjacent δ x s.site → P ∈ V

theorem mirror_road (hc : sameClock T T') (hm : ∀ x, W x → MirrorsAt δ T φ φ' V V' x)
    (hr : Traffic.reflects (Road δ T A φ V Zone) δ (first A) W α q₀) :
    Traffic.reflects (Road δ T' A φ' V' Zone) δ (first A) W α q₀ := by
  have hf (b : B) (x) (hx : W x) (p) :
      Detected T φ (A b) x p ↔ Detected T' φ' (A b) x p := by
    have he : flags T A φ b x = flags T A φ' b x :=
      flags_congr fun _ q _ hq => (hm x hx).1 _ q hq
    exact (iff_of_eq (congrFun he p)).trans (detected_clock hc)
  constructor
  · intro k x hx hp
    apply hr.1 k x hx
    rw [Road,decide_eq_true_eq] at hp ⊢
    obtain ⟨b,hb⟩ := hp
    exact ⟨b,by rwa [hf b x hx,hf b x hx]⟩
  intro b x hx hw
  apply hr.2 b x hx
  rcases hw with h|h|h|⟨P,hp,ht,s,hl,ha⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (by rwa [hf b x hx,hf b x hx])))
  simp only [Touches,← hc.same_track] at ht
  exact .inr (.inr (.inr ⟨P,(hm x hx).2 P hp s hl ha,ht,s,hl,ha⟩))

end AH.Census.Group.Heat.Motion.Passage
