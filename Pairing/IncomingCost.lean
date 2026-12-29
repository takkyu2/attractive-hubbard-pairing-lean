module

public import Pairing.TakenBins
public import Pairing.GuardScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform estimate of the contact into one site using its lattice degree -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "𝒵" => allocated e I F c S D T L

omit [Fintype X] [Fintype I] in
theorem near_src {x y : X} (h : nextTo δ x y) : ∃ d, near δ y d = x := by
  obtain ⟨⟨⟨z,i⟩,b⟩,rfl,rfl⟩ := h
  exact ⟨(i,!b),by cases b <;> simp [near,offset,src,dst]⟩

omit [Fintype X] in
theorem predecessors (s : Finset J) (e : J ↪ X) (δ : I → X) (y : X) :
    (s.filter fun j => nextTo δ (e j) y).card ≤ 2*Fintype.card I := by
  have hs : (s.filter fun j => nextTo δ (e j) y).image e ⊆ univ.image (near δ y) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd⟩ := near_src (mem_filter.mp hj).2
    exact mem_image.mpr ⟨_,mem_univ _,hd⟩
  have hh := (card_le_card hs).trans card_image_le
  rwa [card_image_of_injective _ e.injective,card_univ,dir_card] at hh

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem hit_count (s : Finset J) (e : J ↪ X) (Z : Finset X) :
    (s.filter fun k => e k ∈ Z).card ≤ Z.card := by
  rw [← card_image_of_injective _ e.injective]
  apply card_le_card
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hk).2

variable [Fintype B] [Fintype J] {D₀ : ℝ} {E : Finset (Deck e I F c S D T L)} {Z : B → Finset X}
  (g : Prepared e δ F c S D T K L h t U β η)
  (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hη : 0 < η)
  (hd : Simple δ) (hf : Fine D₀ η (dilate t U))
  (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)

local notation "τ₀" => β*scale t U
local notation "Δ" => (fun i => duration (Bin.indices (D i)) (τ₀))
local notation "J₀" => sites F c
local notation "d₀" => Fintype.card I

include g ht hU hβ hη hd hf hg

theorem Prepared.incoming (i : B) (hs : Straight (D i)) (hp : (D i).indices ⊆ S)
    (hl : D₀ ≤ Δ i) {k : J} (hk : k ∈ J₀) :
    siteContact e δ F c S T L t β (D i) k ≤ 2*d₀ * ((1 + 5*η) * Δ i) := by
  have hΔ : 0 ≤ Δ i := by unfold duration scale dt; positivity
  have hb := (hf.boundary ht hU hβ hη hg hl).2
  unfold siteContact
  rw [← sum_filter]
  refine le_trans (sum_le_sum (g := fun _ => (1+5*η)*Δ i) ?_) ?_
  · intro j hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    obtain ⟨d,hj',hk'⟩ := ha
    have hn : j ≠ k := fun h => Strong.arc_distinct hd d (hk'.symm.trans ((congrArg e h).symm.trans hj'))
    have h₁ := (mem_filter.mp hj).2
    have h₂ := (mem_filter.mp hk).2
    have hm := measured_upper I hs hp (g.clean.read.pins i) h₁ h₂ ht hU hβ (g.clean.rates i h₁ h₂ hn)
    linarith only [hm,hb]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast predecessors J₀ e δ (e k)) (by positivity)

def visitTime (D : B → Bin n) (Z : B → Finset X) (τ : ℝ) :=
  ∑ i, ((Z i).card:ℝ) * duration (D i).indices τ

theorem Prepared.contact_bound (hv : Visits E Z) (hp : fills S D) (hs : ∀ i, Straight (D i))
    (hl : ∀ i, D₀ ≤ Δ i) :
    (dt (side n)*β*t)^2 * removedContact δ T 𝒜 E ≤
      (2*d₀*(1+5*η)) * visitTime D Z (τ₀) := by
  refine (hv.aggregate hp δ t β).trans ?_
  rw [visitTime,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hΔ : 0 ≤ Δ i := by unfold duration scale dt; positivity
  refine (sum_le_sum (fun k hk => g.incoming ht hU hβ hη hd hf hg i
    (hs i) (hp.1.sub i) (hl i) (mem_filter.mp hk).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hit_count J₀ e (Z i)))
    (by positivity)).trans_eq (by ring)

end AH.Census.Group
