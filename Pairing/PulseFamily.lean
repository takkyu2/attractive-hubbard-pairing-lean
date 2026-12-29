module

public import Pairing.PulseReady
public import Pairing.PulseBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All moves of a timed word and recovery of their window positions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "φ" => projected e S T
local notation "Λ₂" => lines δ t U μ β T'

variable {η : ℝ}
local notation "Y" => dilate t U

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable [Fintype B] [Fintype ρ] {f : ρ → Block X I n}
  {b₀ : ρ → B} {j₀ k₀ : ρ → J} {i₀ : ρ → ℕ}
local notation "𝓥" => Finset.image f univ

def Family (e : J ↪ X) (S : Finset (Coord n)) (T : Record X (side n))
    (D : B → Bin n) (j k : ρ → J) (b : ρ → B) (h : ℕ) (i : ρ → ℕ)
    (f : ρ → Block X I n) :=
  ∀ l, Jump e S T (D (b l)) (j l) (k l) h (i l) (f l)

def lineMass (e : J ↪ X) (S : Finset (Coord n)) (T : Record X (side n))
    (D : B → Bin n) (j k : ρ → J) (b : ρ → B) (i : ρ → ℕ) (t β : ℝ) :=
  ∏ l, liveAmplitude T (D (b l)) (projected e S T) (j l) (k l) t β (i l)^2

def confined (I : Type) [Fintype I] (S : Finset (Coord n)) (V : Finset (Block X I n)) :=
  ∀ z ∈ V, ∃ v, z.lower.lo = pinSlot X I v ∧ Wire.zIndex n v ∈ S

local notation "ω" => Family e S T D j₀ k₀ b₀ h i₀ f
local notation "Y₁" => lineMass e S T D j₀ k₀ b₀ i₀ t β

omit [Fintype B] [Fintype ρ] in
theorem family (I : Type) [Fintype I] (hb : ∀ i, Straight (D i))
    (hi : ∀ l, i₀ l ∈ choices (D (b₀ l)) φ (j₀ l) (k₀ l) h) :
    ∃ f : ρ → Block X I n, Family e S T D j₀ k₀ b₀ h i₀ f :=
  Classical.axiomOfChoice fun l => realize I (hb _) (hi l)

omit [Fintype ρ] in
theorem Family.inj (a : ω) (hd : Layout S D) (hb : Function.Injective b₀) :
    Function.Injective f := by
  intro i j he
  exact hb (Jump.bin hd (a i) (he.symm ▸ a j))

omit [Fintype B] in
theorem Family.inside (a : ω) (hd : Layout S D) : confined I S 𝓥 := by
  intro z hz
  obtain ⟨l,_,rfl⟩ := mem_image.mp hz
  obtain ⟨v,he,hv⟩ := (a l).start
  exact ⟨v,he,hd.sub _ hv⟩

theorem Family.slots {i₁ : ρ → ℕ} {f' : ρ → Block X I n}
    (a : ω) (a' : Family e S T D j₀ k₀ b₀ h i₁ f')
    (hd : Layout S D) (hb : Function.Injective b₀) (hf : 𝓥 ⊆ univ.image f') : i₀ = i₁ := by
  funext l
  obtain ⟨l',_,he⟩ := mem_image.mp (hf (mem_image_of_mem f (mem_univ l)))
  have ha : Jump e S T (D (b₀ l')) (j₀ l') (k₀ l') h (i₁ l') (f l) := he ▸ a' l'
  obtain rfl := hb (Jump.bin hd (a l) ha)
  exact (a l).slot ha

theorem Family.price (a : ω) (hd : Layout S D) (hb : Function.Injective b₀)
    (hs : Simple δ) (hx : ∀ i, nextTo δ (e (j₀ i)) (e (k₀ i))) (g : sameClock T T')
    (hn : ∀ i, liveAmplitude T (D (b₀ i)) φ (j₀ i) (k₀ i) t β (i₀ i) ≠ 0) :
    Product Λ₂ 𝓥 Y₁ := by
  rw [← g.same_lines]
  exact product (a.inj hd hb) (fun i => (a i).volume (hd.sub _) hs (hx i) ..) hn

omit [Fintype B] [Fintype ρ] in
theorem confined.disjoint {S' : Finset (Coord n)} (f : confined I S V)
    (f' : confined I S' V') (h : Disjoint S S') : Disjoint V V' := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨i,hi,hu⟩ := f z hz
  obtain ⟨j,hj,hv⟩ := f' z hz'
  obtain rfl := (pins_strict X I).injective (hi.symm.trans hj)
  exact disjoint_left.mp h hu hv

end Pulse
end AH.Census.Group
