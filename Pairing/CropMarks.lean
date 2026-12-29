module

public import Pairing.CropBounds
public import Pairing.RideNote
public import Pairing.HeatMetric

/-! # The unique moving tile of a bin and the size of its spatial step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L

open Wick.Clock.ArrayCore
variable [Fintype B] {b₁ b₂ α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)}
  {i₁ i₂ : Deck e I F c S D T L} {l' : ℕ} {G : Spectral.Grid δ (side l')}
  {Y₁ Y₂ Y₃ : Finset X} {x y : X} {r : ℝ}

def taggedAt (e : J ↪ X) (I : Type) [Fintype I] (F : J → C) (c : C) (S : Finset (Coord n))
    (D : B → Bin n) (T : Record X (side n)) (L : ℕ) (b : B) (z : Deck e I F c S D T L) :=
  ∃ s d, display e I F c S D T L z = .move s d ∧ Tagged e F c S T (D b) false s ∧
    Tagged e F c S T (D b) true d

local notation "𝓜" => taggedAt e I F c S D T L

omit [Fintype B] in
theorem tagged_of_change (hi : relocates 𝒜 i₁) : ∃ b, 𝓜 b i₁ := by
  obtain ⟨y,hy⟩ := i₁
  cases y with
  | quiet s p => exact (hi rfl).elim
  | move s d =>
    obtain ⟨b,hb,hd⟩ := hy
    exact ⟨b,s,d,rfl,hb,hd⟩

omit [Fintype B] [Fintype X] in
theorem Heat.unit_step (G : Spectral.Grid δ (side l')) (a : Arc X I) :
    mileage G (src δ a - dst δ a) ≤ 1 := by
  obtain ⟨⟨x,i⟩,s⟩ := a
  have h : mileage G (δ i) ≤ 1 := by
    have he : G.lay.symm (δ i) = Spectral.axis (side l') i := by rw [← G.along,G.lay.symm_apply_apply]
    rw [mileage,he,sum_eq_single i]
    · simpa [Spectral.axis] using int_dist (L := side l') 1
    · intro j _ hj; simp [Spectral.axis,hj,Spectral.dist]
    simp
  cases s <;> simpa [src,dst,miles_neg] using h

variable (g : Scan e δ F c S D T K L h)
include g

theorem taggedAt.unique (h₁ : 𝓜 b₁ i₁) (h₂ : 𝓜 b₁ i₂) : i₁ = i₂ := by
  obtain ⟨s,d,he,hs,hd⟩ := h₁
  obtain ⟨s',d',he',hs',hd'⟩ := h₂
  exact Subtype.ext (he.trans ((g.alone hs hd hs' hd').trans he'.symm))

theorem Scan.unit_step (G : Spectral.Grid δ (side l')) (i₁ : 𝒟) :
    Heat.mileage G ((𝒜 i₁).leaves.2 - (𝒜 i₁).enters.2) ≤ 1 := by
  by_cases h : (𝒜 i₁).enters.2 = (𝒜 i₁).leaves.2
  · rw [h,sub_self,Heat.miles_self]; exact Nat.zero_le _
  obtain ⟨b,s,d,he,hs,hd⟩ := tagged_of_change h
  obtain ⟨z,u,hz⟩ := fired_of_tags hs hd
  obtain ⟨a,ha,ha'⟩ := hz.edge g
  rw [he,hz.sites.1,hz.sites.2,ha,ha']
  exact Heat.unit_step G a

end AH.Census.Group
