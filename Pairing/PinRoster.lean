module

public import Pairing.PinRestore

/-! # Selecting one witnessed route for each closed label and recovering the permutation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {T T' : Record X (side n)} {test : X → X → Option Bool → Route X I A A' → Prop}
    {mode : Option Bool} {t : Trip X B C I}
local notation "𝙏" => pinCheck A A' δ T' test
local notation "𝙍" => ShownRow A A' δ T p test
variable {α : ι → X} {γ : Y → X} {z : Word B I} {a : ℕ}
    {U₀ T₀ : Record X (side n)} {b : Fin (side n)} {q : Bool}
    {E₀ : Set (Itinerary X)} {k : ℕ}
local notation "𝙀" => rawExterior A A' δ p 𝙏
local notation "𝙁" => rawList A A' δ p 𝙏
local notation "𝙃" => itinerary δ (first A) (first A')

theorem pinCheck.closure (hc : sameClock T T') :
    𝙁 none T = {a | ∃ x y v, 𝙍 x y none v ∧ a = 𝙃 x y v.1} := by
  ext a
  constructor
  · rintro ⟨x,y,s,t,h,h',he,rfl⟩
    obtain rfl : s = none := he.elim id id
    obtain ⟨z,hz⟩ := pinCheck.read hc h h'
    exact ⟨x,y,⟨t,z⟩,hz,rfl⟩
  rintro ⟨x,y,v,hv,rfl⟩
  exact ⟨x,y,none,v.1,hv.step,hv.checked hc,.inl rfl,rfl⟩

theorem pinCheck.register (hc : sameClock T T') (hp : Injective p)
    (hx : Injective α) (hy : Injective γ)
    (he : 𝙀 none T = (Set.range α,Set.range γ,U₀)) :
    ∃ (r : ι ≃ Y) (f₀ : ι → Route X I A A'),
      (∀ i, 𝙍 (α i) (γ (r i)) none (f₀ i)) ∧
      wipe A A' (Set.range fun i => 𝙃 (α i) (γ (r i)) (f₀ i).1) T = U₀ := by
  have h₁ : Prod.fst '' 𝙁 none T = Set.range α := congrArg Prod.fst he
  have h₂ : (fun a : Itinerary X => a.2.1) '' 𝙁 none T = Set.range γ :=
    congrArg (fun q => q.2.1) he
  have h₃ : wipe A A' (𝙁 none T) T = U₀ := congrArg (fun q => q.2.2) he
  rw [pinCheck.closure hc] at h₁ h₂ h₃
  have hh (i : ι) : ∃ j v, 𝙍 (α i) (γ j) none v := by
    have ha := h₁.symm ▸ (Set.mem_range_self (f := α) i)
    obtain ⟨_,⟨x,y,v,hv,rfl⟩,ha⟩ := ha
    have hb : y ∈ Set.range γ := h₂ ▸ ⟨_,⟨x,y,v,hv,rfl⟩,rfl⟩
    obtain ⟨j,rfl⟩ := hb
    change x = α i at ha
    exact ⟨j,v,ha ▸ hv⟩
  choose f rows hf using hh
  have hfi : Injective f := by
    intro i j hij
    by_contra hn
    exact ((hf i).step.distinct (hf j).step (hx.ne hn)).2.2 (congrArg γ hij)
  have hfs : Surjective f := by
    intro j
    have hb := h₂.symm ▸ (Set.mem_range_self (f := γ) j)
    obtain ⟨_,⟨x,y,v,hv,rfl⟩,hb⟩ := hb
    have ha : x ∈ Set.range α := h₁ ▸ ⟨_,⟨x,y,v,hv,rfl⟩,rfl⟩
    obtain ⟨i,rfl⟩ := ha
    exact ⟨i,hy (((hf i).step.same hv.step hp rfl).2.1.trans hb)⟩
  refine ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,rows,hf,?_⟩
  refine Eq.trans (congrArg (fun D => wipe A A' D T) ?_) h₃
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,_,hf i,rfl⟩
  rintro ⟨x,y,v,hv,rfl⟩
  have ha : x ∈ Set.range α := h₁ ▸ ⟨_,⟨x,y,v,hv,rfl⟩,rfl⟩
  obtain ⟨i,rfl⟩ := ha
  exact ⟨i,(hf i).step.same_itinerary hv.step hp rfl⟩

end Passage
end AH.Census.Group.Heat.Motion
