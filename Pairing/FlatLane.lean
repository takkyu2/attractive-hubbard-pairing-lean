module

public import Pairing.FlatRead
public import Pairing.BlankFields

/-! # Visibility and exclusion at either end of an installed step -/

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
local notation "π₀" => pinSlot X I
local notation "𝓔" => Ribbon S A L
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝕜" => ({Bin.first (A b),Bin.first (A b)+1} : Finset ℕ)
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word

structure VisibleBand (δ : I → X) (T : Record X (side n)) (S : Finset (Coord n))
    (A : B → Bin n) (L : ℕ) (φ : Node X I (side n) → ℝ) (τ : Traffic B X)
    (α : ι → X) (words : ι → Word B I) (layer : ι → Node X I (side n) → ℝ)
    (Z : Finset ι) : Prop where
  band : Ribbon S A L
  background : Covers T φ τ A
  watch : ∀ i ∈ Z, Watch T A (layer i) δ (α i) (words i)
  observe : ∀ i ∈ Z, ∀ k, Observed T A (site δ (fun j => Bin.first (A j)) (α i) (words i) k)
  places : ∀ i ∈ Z, τ.allowed δ (fun j => Bin.first (A j)) (α i) (words i)
  separate : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → clear δ (fun j => Bin.first (A j)) (α i) (α j) (words i) (words j)
  flat : ∀ i ∈ Z, ∀ k y, Photo.adjacent δ (site δ (fun j => Bin.first (A j)) (α i) (words i) k) y →
    ∀ b, ¬τ.wall b (site δ (fun j => Bin.first (A j)) (α i) (words i) k) → SameAt T (A b) φ y

theorem Viewing.observed {J Ω : Type} [Fintype J] [Fintype ι]
    {e : J ↪ X} {π : X → Ω} {ρ : Ω → Ω → ℕ} {home : ι → Ω}
    {r N K R : ℕ} {ν η E : ℝ}
    (h : Viewing e δ T φ S A π ρ home r N K L R t U β ν η E x word) (k : ℕ) :
    Observed T A (𝒲 k) := by
  obtain ⟨_,F,c,_,_,_,_,_,_,ha,hp,hx,_⟩ := h
  obtain ⟨l,hl,he⟩ := (hx k).1
  change Observed T A (site δ (first A) x word k)
  rw [← he]
  exact observed_of hp ha.band hl

theorem Covers.endpoint (h : Covers T φ τ A) (r : 𝓔) (ha : τ.allowed δ (fun j => Bin.first (A j)) x word)
    (hk : k ∈ 𝕜) (hl : a < (A b).len) (hx : T ((A b).stage a) = some (𝒲 k,p)) :
    φ (π₀ ((A b).stage a),𝒲 k) = 0 := by
  by_contra hn
  have hb := r.where_in (i := b) hl
  have hm := h b ((A b).stage a) (𝒲 k) p hb.1 hb.2
    ((fine_some I _).mpr ⟨_,rfl,hx⟩) hn
  by_cases hw : word b = none
  · obtain ⟨l,hl',hv⟩ := hm.1
    rw [fixed_step (rank_first r) hw hk,← fixed_step (rank_first r) hw hl',ha.1] at hv
    contradiction
  have hv := hm.2 k hk
  rw [ha.1] at hv
  exact ha.2 b hw k hk (hv.resolve_left (by decide))

omit [Fintype I] [Fintype X] in
theorem site_near (r : 𝓔) :
    Photo.adjacent δ (𝒲 (A b).first) (𝒲 ((A b).first+1)) := by
  rw [site_step (rank_first r)]
  let z := trail δ (fun j => Bin.first (A j)) x word b
  cases he : word b with
  | none => exact Or.inl (by simp [direction,trail])
  | some a =>
    right
    change nextTo δ z (near δ z a)
    by_contra hn
    have hp := Field.bond_dir δ z a
    rw [Field.bond,ite_eq_right hn] at hp
    exact zero_ne_one hp

end AH.Census.Group.Heat.Motion.Passage
