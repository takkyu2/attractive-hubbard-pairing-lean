module

public import Pairing.SocketPay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All assignments of nonzero mass have endpoint labels within reach -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

variable {C : Type} (L : Frame C)
  {ρ : C → C → ℕ} {q b y ε : ℝ} {D k : ℕ}
  [Fintype σ] [DecidableEq σ]
  (A : Socket L.I L.Y σ) (M : (L.I → Pick L.Y) → L.Paths → Finset L.I → SqR σ)

variable {L A} {E : Type} [Fintype E] [Fintype C]
    {u v : E → C} {p : Bool → C} {B N a : ℕ} {c h η ξ : ℝ}
    {l : L.I → Pick L.Y} {π : σ → Ω} {F : Ω → C}
    (H : L.Ready u v p ρ B k N D b η c q)

include H
omit [Fintype σ] [DecidableEq σ] in
theorem Frame.Ready.ends_near (hw : Socket.viable L.W l)
    (hx : ∀ i, F (π (A.early i)) = L.origin i)
    (hy : ∀ y, F (π (A.late y)) = L.d y)
    (hz : ∀ i j z x, L.W i ⟨j,some z⟩ x ≠ 0 →
      ρ (L.origin i) (F (π (A.gain z))) ≤ k ∧ ρ (L.origin i) (F (π (A.loss z))) ≤ k) :
    A.nearby π l F ρ L.origin k := by
  refine Socket.near_of H.metric hx ?_ ?_
  · intro i
    obtain ⟨x,h⟩ := hw i
    rw [hy]
    exact H.short _ _ _ h
  intro i z hi
  obtain ⟨x,h⟩ := hw i
  rw [show l i = ⟨(l i).y,some z⟩ by rw [← hi]] at h
  exact hz _ _ _ _ h

theorem Frame.Ready.measured (A : Socket L.I L.Y σ) :
    (L.measured A M).Ready u v p ρ B k N D b η c q := by
  cases H
  constructor <;> assumption

theorem Prices.apply (g : Prices L A M ρ a h y ε) (ha : A.Distinct)
    (ha' : k ≤ a) (m : Socket.Margin ξ h y ε a k) :
    (L.measured A M).Changes (Socket.allowance ρ L.origin ξ k) :=
  g.changes ha H.metric (fun e => (H.close e).trans ha') m

end AH.Fibre.Lane
