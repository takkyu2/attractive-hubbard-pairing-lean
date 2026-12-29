module

public import Pairing.JumpRoster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The whole amplitude cost and its clock-independent upper bound -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L

variable {T' : Record X (side n)}
local notation "τ₀" => (β * scale t U)

variable {ρ : Type} [Fintype ρ] {q : ρ → Leap B J} {w : Tickets D q}
local notation "Π₁" => likelihood e S D T q t β h
local notation "A₁" => leapMass D q τ₀

variable [Fintype B] {E : Finset (Deck e I F c S D T L)} {f : ρ → Deck e I F c S D T L}
open Wick.Clock.ArrayCore
local notation "Λ₀" => pieces Λ 𝒜

theorem JumpRoster.price (p : JumpRoster e I F c S D T L E q w f)
    (g : Prepared e δ F c S D T K L h t U β η) (hd : Simple δ) (hl : Layout S D)
    (ht : 0 < t) (hβ : 0 < β) (hU : 0 < U) (hη : 0 < η) (hc : η ≤ 1)
    (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h) :
    (∏ j ∈ E, (Λ₀ j).volume^2) ≤ (1+6*η)^K * A₁ * Π₁ w := by
  have a : Scan e δ F c S D T K L h := ⟨hd,hl,g.clean.read⟩
  rw [p.exact_price a]
  apply mul_le_mul_of_nonneg_right _ likelihood_nn
  have hh (i : ρ) := g.rate ht hβ hU hη hc hg (q i).bin
    (p.fires i).1 (p.fires i).2.1 ((p.fires i).ne a)
  apply (prod_le_prod₀ (fun _ _ => live_nn) (fun i _ => hh i)).trans
  rw [prod_mul_distrib,prod_const,card_univ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [hη]) (p.count a)) (jump_nn (by unfold scale; positivity))

omit [Fintype B] in
theorem list_moves (E : Finset (Deck e I F c S D T L)) :
    ∃ (ρ : Type) (_ : Fintype ρ) (q : ρ → Leap B J) (w : Tickets D q)
        (f : ρ → Deck e I F c S D T L),
      JumpRoster e I F c S D T L E q w f := by
  let W := E.filter fun j => ∃ s d, 𝒜 j = .move s d
  have hh (a : ↥W) : ∃ z : Leap B J, ∃ u : Fin (D z.bin).len, Fired e F c S D T z u (𝒜 a.val) := by
    obtain ⟨s,d,he⟩ := (mem_filter.mp a.property).2
    have ha : availableBlock e F c S D T L (𝒜 a.val) := a.val.property
    rw [he] at ha ⊢
    obtain ⟨i,ha,hd⟩ := ha
    exact fired_of_tags ha hd
  choose q w hq using hh
  refine ⟨↥W,inferInstance,q,w,Subtype.val,Subtype.val_injective,fun i => (mem_filter.mp i.property).1,
    hq,?_⟩
  intro j hj s d he
  exact ⟨⟨j,mem_filter.mpr ⟨hj,_,_,he⟩⟩,rfl⟩

end AH.Census.Group
