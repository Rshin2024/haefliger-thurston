import Family.MManyQuiet
import Family.MManyTransfer
import Family.MManyEval
import Family.MSubseq
import Family.AHead

/-! A single selected row contains the experiments. Every other row
has a fixed prefix and tails tending to the identity. -/
noncomputable section
namespace HTFamily.Many
open Filter M
open scoped Topology

variable {d : ℕ} [NeZero d]

variable {δ : ℝ} (Z : Batch d δ) {l k : ℕ} {z : Fin l → ℤ} {i : Fin l}
  {N : ℕ} {a : Fin l → Code} {c : Fin l → ℕ → Code}

theorem isolate (det : GDetect d)
    (hi : z i ≠ 0) (ht : Tracks (a i) N (c i))
    (hq : ∀ j, j ≠ i → Quiet (a j) N (c j))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : Fin k → ℤ} {C : ℕ}
    (he : ∀ n, Fills (∑ j, z j • torus (Z.A.patch (c j (φ n)))
      (Z.B.patch (c j (φ n)))) k w C) : False := by
  let F : Fin l → Maps d := fun j n => Z.A.patch (c j n)
  let G : Fin l → Maps d := fun j n => Z.B.patch (c j n)
  obtain ⟨ψ, hψ, hfill⟩ := transfer (F := fun j => F j ∘ φ) (G := fun j => G j ∘ φ) he
  let η := φ ∘ ψ
  have hη : StrictMono η := hφ.comp hψ
  obtain ⟨p, r, ε, hp⟩ := Z.A.split ht
  obtain ⟨q, s, ε', hq'⟩ := Z.B.split ht
  have hf := head_sub hp hη
  have hg := head_sub hq' hη
  obtain ⟨T,hT⟩ := experiment_subseq (Z.experiment N) hη
  have sep (n : ℕ) (x : E d) :
      (F i ∘ η) n x = x ∨ (G i ∘ η) n x = x := Z.separated (c i (η n)) x
  obtain ⟨ω,hω,hne,h₀⟩ := det (F i ∘ η) (G i ∘ η) _ _ _ T hf.1 hg.1 hf.2.1 hg.2.1
    sep hf.flat_sub hg.flat_sub hT
  refine obstruction (F := fun j => F j ∘ η) (G := fun j => G j ∘ η)
    (w := w) i hi ω hω hne ?_ hfill
  intro j hj
  obtain ⟨_,_,_,hF⟩ := quiet_head Z.A (hq j hj)
  obtain ⟨_,_,_,hG⟩ := quiet_head Z.B (hq j hj)
  have u := head_sub hF hη
  have v := head_sub hG hη
  exact (h₀ _ _ u.1 v.1 v.flat).trans (h₀ _ _ v.1 u.1 u.flat).symm

end HTFamily.Many
