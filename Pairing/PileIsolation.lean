module

public import Pairing.BundleTiling
public import Pairing.IsolateCut
public import Pairing.StrandEdit
public import Pairing.Contact

/-! # No conflicts between removals in nonadjacent observation sets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth N (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "𝒜" => row A
local notation "𝒰" => collect E
local notation "𝒞" => retained (I := I) (N := N) 𝒜 𝒰
local notation "𝒟" => (fun c => retained (I := I) (N := N) (A c) (E c))
local notation "𝒮" => lastSpan 𝒜 (key r)
local notation "ℬ" => firstSpan 𝒜 (key l)

def apart (δ : I → X) (V : C → Finset X) :=
  ∀ c b, ∀ x ∈ V c, ∀ y ∈ V b, nextTo δ x y → c = b

theorem apart.silent {s d : Strip X I N} (hg : apart δ V)
    (hc : c ≠ b) (hs : s.site ∈ V c) (hd : d.site ∈ V b) : Panel.silent δ T s d :=
  fun a ha hb => (hc (hg _ _ _ hs _ hd ⟨a,ha,hb⟩)).elim

omit [AddCommGroup X] in
theorem keep_iff {U : Type} [Fintype U] {D : U → Placed (Depth N (width X I)) X}
    {F : Finset U} {i : U} :
    i ∈ retained (I := I) (N := N) D F ↔ i ∉ F ∧ ∃ a b, D i = .move a b :=
  ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩

variable (hg : apart δ V) (hi : inside V A)
include hg hi

theorem isolate (ha : ∀ c, isolated δ T (A c)) : isolated δ T 𝒜 := by
  rintro ⟨c,j⟩ ⟨b,k⟩ s d s' d' hs hd u a hu hv
  change A c j = _ at hs
  change A b k = _ at hd
  have hj := (hi c j).2
  have hk := (hi b k).1
  rw [hs] at hj
  rw [hd] at hk
  have he : c = b := hg c b _ hj _ hk
    ⟨a,(mem_foot_quiet.mp hu).2,(mem_foot_quiet.mp hv).2⟩
  subst b
  exact congrArg (Sigma.mk c) (ha c j k s d s' d' hs hd u a hu hv)

variable [Fintype C] [∀ c, Fintype (σ c)]

theorem clear (h : ∀ c, ClearCuts δ T (A c) (𝒟 c)
    (lastSpan (A c) (r c)) (firstSpan (A c) (l c))) :
    ClearCuts δ T 𝒜 𝒞 𝒮 ℬ := by
  refine ⟨fun j => (h j.1).gap j.2,?_,?_⟩
  · rintro ⟨c,i⟩ ⟨b,j⟩
    by_cases hc : c = b
    · subst b
      exact (h c).across i j
    exact hg.silent hc (hi c _).1 (hi b _).2
  rintro ⟨c,k⟩ hk s d he ⟨b,i⟩
  change A c k = _ at he
  by_cases hc : c = b
  · subst b
    have hv : k ∈ 𝒟 c := keep_iff.mpr ⟨fun hh =>
      (keep_iff.mp hk).1 (member.mpr hh),s,d,he⟩
    exact (h c).kept k hv s d he i
  have hv := hi c k
  rw [he] at hv
  exact ⟨hg.silent hc hv.2 (hi b _).2,hg.silent (Ne.symm hc) (hi b _).1 hv.1⟩

end AH.Sweep.Panel.Collection
