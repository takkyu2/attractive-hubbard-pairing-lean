module

public import Pairing.FlatLaw

/-! # The existing traffic screen makes every neighbour of a permitted move static -/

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
local notation "𝕓" => (A b)

variable [Fintype ι] [Fintype Y]
variable (r : Ribbon S A L) (hg : Fixed δ T t U μ β G base ports L)
    (hd : Simple δ) (hi : InitialLaw G base ports φ)
    (hp : Sockets I T ports (terminals I α γ mid τ₀ τ₁ τ₂))
    (ht : ∀ v, Wire.zIndex n v ∈ S → τ₀ ≤ pinSlot X I v ∧ pinSlot X I v < τ₂)
    (hf : Screen δ T τ A base) (hc : encloses G S y)
    (ha : Photo.adjacent δ x y) (hw : ¬τ.wall b x)
include r hg hd hi hp ht hf hc ha hw

theorem flat_between (hu : T u = some (y,p)) (hv : T v = some (y,q))
    (hl : (A b).first ≤ u.val) (hr : v.val < (A b).stop) (he : u ≤ v) :
    φ (π₀ u,y) = φ (π₀ v,y) := by
  by_contra hn
  have hh (w : Fin (side n)) (hw₀ : u ≤ w) (hw₁ : w ≤ v) : Wire.zIndex n w ∈ S :=
    r.fill.1.sub b (r.inside b (hl.trans hw₀) (lt_of_le_of_lt hw₁ hr))
  obtain ⟨s,hs,hy,h₀,h₁,hn'⟩ := span_change hg.gaps hu hv he
    (fun w hw₀ hw₁ => hc w (hh w hw₀.le hw₁)) hn
  obtain ⟨z,hz,hz'⟩ := hi.interior hp hs hn'
    ((ht u (hh u le_rfl he)).1.trans h₀) (h₁.trans_lt (ht v (hh v he le_rfl)).2)
  obtain ⟨w,hw'⟩ := hg.track_exists hd hs hz hz'
  obtain ⟨h₂,h₃⟩ := track_inside (hg.gaps s hs) hw'
  have h₄ := (pins_strict X I).lt_iff_lt.mp (h₀.trans_lt h₂)
  have h₅ := (pins_strict X I).lt_iff_lt.mp (h₃.trans_le h₁)
  have h₆ : Wire.zIndex n w ∈ (A b).indices := r.inside b (hl.trans h₄.le) (lt_trans h₅ hr)
  exact hw (hf z hz b (.inr ⟨s,hz',w,hw',h₆⟩) s hz' x (by rwa [hy]))

theorem flat_neighbour : SameAt T 𝕓 φ y := by
  intro i p h₁ hv j q h₂ hu
  have h := r.where_in (i := b) h₁
  have h' := r.where_in (i := b) h₂
  rcases le_total ((A b).stage i) ((A b).stage j) with he|he
  · exact flat_between r hg hd hi hp ht hf hc ha hw hv hu h.1 h'.2 he
  exact (flat_between r hg hd hi hp ht hf hc ha hw hu hv h'.1 h.2 he).symm

end AH.Census.Group.Heat.Motion.Passage
