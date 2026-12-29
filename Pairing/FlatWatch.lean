module

public import Pairing.FlatLane

/-! # An installed site is read entirely from its own row at every visit of the bin -/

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
local notation "𝒫₁" => (fun i => site δ (fun j => Bin.first (A j)) (α i) (words i))
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word
local notation "𝒪" => overlay φ layer Z
local notation "𝓕" => flags T A 𝒪
local notation "𝓡" => portsAt δ (fun j => Bin.first (A j)) α words Z

theorem Watch.away (h : Watch T A φ δ x word) (r : 𝓔)
    (hz : ∀ k ∈ 𝕜, y ≠ 𝒲 k) (hl : a < (A b).len) : φ (π₀ ((A b).stage a),y) = 0 := by
  have he : y ≠ beforeBin A δ x word b := by
    rw [← as_bin]
    exact hz _ (mem_insert_self ..)
  have he' := hz ((A b).first+1) (by simp)
  rw [site_step (rank_first r),as_bin] at he'
  simpa only [Wire.pin,ite_eq_right he,ite_eq_right he',or_self] using h.either b a y hl

omit [Fintype X] [AddCommGroup X] in
theorem wire_nonzero : Wire.pin x y ≠ 0 ↔ y = x := by
  simp [Wire.pin]

namespace VisibleBand
variable (h : VisibleBand δ T S A L φ τ α words layer Z)
include h

theorem off_row (he : ¬coveredAt (𝓡 b) y)
    (hl : a < (A b).len) : 𝒪 (π₀ ((A b).stage a),y) = φ (π₀ ((A b).stage a),y) := by
  rw [overlay,sum_eq_zero,add_zero]
  intro i hi
  refine (h.watch i hi).away h.band ?_ hl
  intro k hk hx
  exact he ⟨_,_,⟨_,hi,rfl,rfl⟩,hx.symm ▸ site_pair hk⟩

theorem on_row (hi : i ∈ Z) (hk : k ∈ 𝕜) (hl : a < (A b).len)
    (hx : T ((A b).stage a) = some (𝒫₁ i k,p)) :
    𝒪 (π₀ ((A b).stage a),𝒫₁ i k) = layer i (π₀ ((A b).stage a),𝒫₁ i k) := by
  rw [overlay,h.background.endpoint h.band (h.places i hi) hk hl hx,zero_add,sum_eq_single_of_mem i hi]
  intro j hj hn
  exact (h.watch j hj).away h.band
    (fun _ hm => (h.separate _ hi _ hj hn.symm).several (rank_first h.band) hk hm) hl

theorem before (hi : i ∈ Z) (hk : k ∈ 𝕜) :
    𝓕 b (𝒫₁ i k) false ↔ 𝒫₁ i k = 𝒫₁ i (A b).first := by
  obtain ⟨a,p,ha,hp,hl⟩ := ((h.observe _ hi k).ends b).1
  refine (initial_signal ha hp hl).trans ?_
  rw [h.on_row hi hk ha hp,(h.watch i hi).initial _ _ _ p ha hp hl,← as_bin]
  exact wire_nonzero

theorem after (hi : i ∈ Z) (hk : k ∈ 𝕜) :
    𝓕 b (𝒫₁ i k) true ↔ 𝒫₁ i k = 𝒫₁ i ((A b).first+1) := by
  obtain ⟨a,p,ha,hp,ht⟩ := ((h.observe _ hi k).ends b).2
  refine (final_signal ha hp ht).trans ?_
  rw [h.on_row hi hk ha hp,(h.watch i hi).final _ _ _ ha ht]
  have he : 𝒫₁ i ((A b).first+1) = beforeBin A δ (α i) (words i) b + direction δ (words i b) :=
    (site_step (rank_first h.band) _ _ _).trans (by rw [as_bin])
  rw [he]; exact wire_nonzero

end VisibleBand

end AH.Census.Group.Heat.Motion.Passage
