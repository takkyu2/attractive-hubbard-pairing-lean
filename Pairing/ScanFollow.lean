module

public import Pairing.ScanShown

/-! # Following a tested row when only the tested trajectory is known to stay inside -/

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
local notation "𝓔" => Ribbon S A L
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒟" => (fun j => Bin.first (A j))
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word
local notation "𝓖" => flags T A φ

variable {V : X → Prop}
local notation "𝙐" => (EndBits δ T A φ V α words)
local notation "𝙒" => (BinPath δ 𝒟 𝓖 x word)

omit [Fintype X] [Fintype I] in
theorem BinEdge.follow {F : X → Bool → Prop} {z : X}
    (he : BinEdge δ F x y) (ha : Photo.adjacent δ x z)
    (h₁ : F x true ↔ x = z) (h₂ : F z false ↔ z = x) (h₃ : F z true) : z = y := by
  by_cases hn : x = z
  · exact hn.symm.trans (he.off (h₁.mpr hn))
  have hy : x ≠ y := by rintro rfl; exact hn (h₁.mp he.finish)
  have hp : varies F z := fun hu => hn (h₂.mp (hu.mpr h₃)).symm
  have hz := he.guard hy x (mem_insert_self ..) z ha hp
  simp only [mem_insert,mem_singleton] at hz
  exact hz.resolve_left (Ne.symm hn)

section
variable {d : B → ℕ} {F : B → X → Bool → Prop} {w' : Word B I}
local notation "𝐗" => (site δ d x word)
local notation "𝐘" => (site δ d y w')

omit [Fintype I] [Fintype X] in
theorem BinPath.agree (hw : BinPath δ d F y w') (ha : x = y)
    (hv : ∀ k z, Photo.adjacent δ (𝐘 k) z → V z)
    (step : ∀ b, ∃ c, d b = c ∧ Photo.adjacent δ (𝐗 c) (𝐗 (c+1)) ∧
      ∀ k, k ∈ ({c,c+1} : Finset ℕ) → V (𝐗 k) →
      (F b (𝐗 k) false ↔ 𝐗 k = 𝐗 c) ∧ (F b (𝐗 k) true ↔ 𝐗 k = 𝐗 (c+1)))
    (k : ℕ) : 𝐗 k = 𝐘 k := by
  induction k with
  | zero => simp [site,before,walked,ha]
  | succ k ih =>
    by_cases hb : ∃ b, d b = k
    · obtain ⟨b,rfl⟩ := hb
      have he := hw b
      have hv' := hv (d b)
      rw [← ih] at he hv'
      obtain ⟨_,rfl,hn,hp⟩ := step b
      have h₁ := hp (d b) (by simp) (hv' _ (.inl rfl))
      have h₂ := hp (d b+1) (by simp) (hv' _ hn)
      exact BinEdge.follow he hn h₁.2 h₂.1 (h₂.2.mpr rfl)
    rw [site_no_bin hb,site_no_bin hb]
    exact ih

end

theorem EndBits.follow
    (h : 𝙐) (hs : (∀ j k, j ≠ k → clear δ 𝒟 (α j) (α k) (words j) (words k))) (r : 𝓔)
    (hw : 𝙒) (hv : (∀ k y, Photo.adjacent δ (𝒲 k) y → V y)) (ha : α i = x) (k : ℕ) : site δ 𝒟 (α i) (words i) k = 𝒲 k := by
  refine BinPath.agree (word := words i) hw ha hv ?_ k
  intro b
  refine ⟨_,rfl,?_,?_⟩
  · exact site_near r
  intro a hk hx
  exact h.exclusive hs r hx hk

theorem EndBits.owner [Nonempty B] (h : 𝙐) (hw : 𝙒) (hv : V x) : ∃ i, α i = x := by
  obtain ⟨b,_,hb⟩ := exists_min_image univ 𝒟 univ_nonempty
  have he : before 𝒟 ((Bin.first (A b))) = ∅ := by
    ext j
    simp [before,not_lt.mpr (hb j (mem_univ j))]
  have hf := (hw b).start
  simp only [site,he,walked,sum_empty,add_zero] at hf
  obtain ⟨j,hj⟩ := (h b _ hv).1.mp hf
  exact ⟨j,by simpa only [site,he,walked,sum_empty,add_zero] using hj⟩


end AH.Census.Group.Heat.Motion.Passage
