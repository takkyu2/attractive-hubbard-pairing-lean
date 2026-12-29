module

public import Pairing.Retile

/-! # Checking the empty links and the unchanged active area on the physical clock -/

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
variable {τ : Type} {T' : Record X N}
  {A' : τ → Placed (Depth N (width X I)) X}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'

variable {p q a b : Bool} {s d : Strip X I N}

omit [AddCommGroup X] in
theorem mem_foot_quiet {u : Fin N} {x : X} :
    (u,x) ∈ foot I T (.quiet s p) ↔ u ∈ track T s ∧ s.site = x := by
  simp [quiet_foot]

theorem separate_tracks (hs : s.BoundedBy ℛ p q) (hd : d.BoundedBy ℛ a b)
    (he : d.hi ≤ s.lo) : Disjoint (track T s) (track T d) := by
  rw [disjoint_left]
  intro u hu hv
  have h₁ := ((active hs (.inr s.site)).mp hu).2.1
  have h₂ := ((active hd (.inr s.site)).mp hv).2.2
  exact not_lt_of_ge he (h₁.trans h₂)

theorem no_link (hs : s.BoundedBy ℛ p q) (hd : d.BoundedBy ℛ a b)
    (he : Disjoint (track T s) (track T d)) : (Λ).submatrix s.pos d.pos = 0 := by
  ext i j
  change Λ (s.pos i) (d.pos j) = 0
  by_contra hn
  obtain ⟨l,hl,_⟩ := entry_exact hn
  obtain ⟨u,hu,hu'⟩ := (serviced I T).mp hl
  obtain ⟨ht,hf⟩ := link_time hn
  change (s.pos i).1 = (d.pos j).1 at ht
  have hs' := ((hs.column_iff (v := s.pos i) hf).mpr ⟨i,rfl⟩).2
  have hd' := ((hd.column_iff (v := d.pos j) (ht ▸ hf)).mpr ⟨j,rfl⟩).2
  exact disjoint_left.mp he ((active hs l).mpr ⟨hu,by rw [hu']; exact hs'⟩)
    ((active hd l).mpr ⟨hu,by rw [hu',ht]; exact hd'⟩)

omit [AddCommGroup X] in
theorem foot_leg (P : Placed (Depth N (width X I)) X) (u : Fin N) (x : X) :
    (u,x) ∈ foot I T P ↔ ∃ s, P.leg s ∧ u ∈ track T s ∧ s.site = x := by
  cases P with
  | quiet s p => simp [Placed.leg,mem_foot_quiet]
  | move s d => simp [move_foot,mem_foot_quiet,Placed.leg,or_and_right,exists_or]

omit [AddCommGroup X] in
theorem mem_spread [Fintype σ] (u : Fin N) (x : X) :
    (u,x) ∈ spread I T A univ ↔ ∃ s, carried A s ∧ u ∈ track T s ∧ s.site = x := by
  simp only [spread,mem_biUnion,mem_univ,true_and,foot_leg,carried]
  exact ⟨fun ⟨i,s,hi,h⟩ => ⟨s,⟨i,hi⟩,h⟩, fun ⟨s,⟨i,hi⟩,h⟩ => ⟨i,s,hi,h⟩⟩

omit [AddCommGroup X] in
theorem same_spread [Fintype σ] [Fintype τ] (h : sameClock T T')
    (hc : ∀ s, carried A s ↔ carried A' s) :
    spread I T A univ = spread I T' A' univ := by
  ext ⟨u,x⟩
  simp only [mem_spread,h.same_track,hc]

end AH.Sweep.Panel
