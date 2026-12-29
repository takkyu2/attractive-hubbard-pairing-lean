module

public import Pairing.RewireTrack

/-! # Temporal separation is needed only for opposite legs of adjacent moves -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {T' : Record X N} {κ : Type} {s d : κ → Strip X I N} {V : Finset σ}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "C" => Rewire.blocks A ℛ₂ V s d
local notation "j₀" => Rewire.index (κ := κ) A ℛ₂ V

variable {L : ℕ}

def silent (δ : I → X) (T : Record X N) (a b : Strip X I N) : Prop :=
  ∀ e : Arc X I, a.site = src δ e → b.site = dst δ e → Disjoint (track T a) (track T b)

theorem silent.exclude {a b : Strip X I N} (h : silent δ T a b)
    {u : Fin N} {e : Arc X I}
    (ha : (u,src δ e) ∈ foot I T (.quiet a false))
    (hb : (u,dst δ e) ∈ foot I T (.quiet b true)) : False := by
  obtain ⟨h₁,h₂⟩ := mem_foot_quiet.mp ha
  obtain ⟨h₃,h₄⟩ := mem_foot_quiet.mp hb
  exact disjoint_left.mp (h e h₂ h₄) h₁ h₃

structure ClearCuts (δ : I → X) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X)
    (V : Finset σ) (s d : κ → Strip X I N) : Prop where
  gap : ∀ i, Disjoint (track T (s i)) (track T (d i))
  across : ∀ i j, silent δ T (s i) (d j)
  kept : ∀ k ∈ V, ∀ a b, A k = .move a b → ∀ i,
    silent δ T a (d i) ∧ silent δ T (s i) b

theorem ClearCuts.isolated (g : ClearCuts δ T A V s d)
    (he : sameClock T T') (hi : isolated δ T A) : isolated δ T' C := by
  intro j k a b a' b' hj hk u e hu hv
  rw [← he.foot_eq] at hu hv
  rcases j with x|j|j <;> rcases k with y|k|k <;>
    simp only [Rewire.blocks] at hj hk <;> try contradiction
  · have h : j.val = k.val := hi _ _ _ _ _ _ hj hk _ _ hu hv
    rw [Subtype.ext h]
  · obtain ⟨rfl,rfl⟩ := Placed.move.inj hk
    exact ((g.kept _ j.property _ _ hj k).1.exclude hu hv).elim
  · obtain ⟨rfl,rfl⟩ := Placed.move.inj hj
    exact ((g.kept _ k.property _ _ hk j).2.exclude hu hv).elim
  obtain ⟨rfl,rfl⟩ := Placed.move.inj hj
  obtain ⟨rfl,rfl⟩ := Placed.move.inj hk
  exact ((g.across j k).exclude hu hv).elim

theorem ClearCuts.vacancies (g : ClearCuts δ T A V s d)
    (he : sameClock T T') (w : Rewire A ℛ₂ V s d)
    {f h : κ → Point X I N}
    (hs : ∀ i, ∃ k, (s i).pos k = f i)
    (hd : ∀ i, ∃ k, (d i).pos k = h i) :
    Vacancies C Λ₂ j₀ f h := by
  apply cut_vacant w hs hd
  intro i
  rw [← he.same_track,← he.same_track]
  exact g.gap i

end AH.Sweep.Panel
