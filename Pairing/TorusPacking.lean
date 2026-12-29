module

public import Pairing.TorusLayout
public import Pairing.PackingLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exceptions on space and imaginary-time tori, at every even refinement -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Filter Topology

variable {n m l k : ℕ}

variable {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X} (g : Grid δ (side l))


theorem geometry : Geometry (length (m := m) g) :=
  ⟨length_zero g,length_swap g,length_triangle g⟩

variable [Fintype X] {t U μ β b : ℝ} (i : I)
abbrev Bond (m : ℕ) (X : Type) := Label m X × Label m X

def sheets (X : Type) (m n k : ℕ) (z : Label m X) := band n k z.1

def failed (t U μ β b : ℝ) (i : I) (m k : ℕ) (R : Record X (side n)) :=
  faults δ t U μ β i (side m) b (sheets X m n k) Prod.snd (length g) R

def markers (t U μ β b : ℝ) (i : I) (m k : ℕ) (R : Record X (side n)) :=
  ((geometry g).pack (failed g t U μ β b i m k R)).choose

def hidden (C : Finset (Bond m X)) (v : Label m X) :=
  ∃ p ∈ C, length g v p.1 ≤ 9*(span (length g) p + 1)

local notation "𝒞" => markers g t U μ β b i m k

theorem controlled (R : Record X (side n)) (v w : Label m X)
    (hh : ¬hidden g (𝒞 R) v ∨ ¬hidden g (𝒞 R) w) :
    rect δ t U μ β i R (side m) (band n k v.1) (band n k w.1) v.2 w.2 <
      2 * budget b (length g v w) := by
  have he : Packing (length g) (failed g t U μ β b i m k R) (𝒞 R) :=
    ((geometry g).pack _).choose_spec
  by_contra! h
  have hc : (v,w) ∈ failed g t U μ β b i m k R := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨p,hp,_,hu,hv⟩ := he.encloses (geometry g) hc
  exact hh.elim (fun h' => h' ⟨p,hp,hu.trans (by unfold radius; omega)⟩)
    (fun h' => h' ⟨p,hp,hv⟩)

local notation "Z₀" => Z δ t U μ β

theorem torus_packing (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∀ P : Finset (Bond m X),
      (∑ R ∈ univ.filter (fun R : Record X (side n) => P ⊆ markers g t U μ β b i m k R),
        probMass δ t U μ β i R) ≤ 3 * Z₀ * ∏ p ∈ P, toll b (span (length g) p) := by
  filter_upwards [packing_law i hs ht hU hμ hβ hb hc (by positivity : 0 ≤ (side m:ℝ))
    Prod.snd (geometry (m := m) g) (length_sum g hd)] with N h n k j hn hj he hk P
  apply h P n j (sheets X m n k) _ hn hj (layout g he hk (by linarith : 1 ≤ b) ha)
  exact fun R hR => ⟨markers g t U μ β b i m k R,((geometry g).pack _).choose_spec,(mem_filter.mp hR).2⟩

end AH.Sweep.Beacon
