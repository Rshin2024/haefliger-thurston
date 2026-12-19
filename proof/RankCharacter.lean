import RankWeight

/-! An algebraic separation criterion in the localized chain space.
We use the linear span of words in the current-algebra generators,
represented simultaneously on chains and on a one-dimensional character. -/
namespace HaefligerThurston.Rank
variable {𝕜 M Γ : Type} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]

inductive WordPair (Θ : Γ → Module.End 𝕜 M) (χ : Γ → 𝕜) :
    Module.End 𝕜 M → 𝕜 → Prop where
  | unit : WordPair Θ χ 1 1
  | gen (i : Γ) : WordPair Θ χ (Θ i) (χ i)
  | add {f g a b} : WordPair Θ χ f a → WordPair Θ χ g b → WordPair Θ χ (f + g) (a+b)
  | scale (s : 𝕜) {f a} : WordPair Θ χ f a → WordPair Θ χ (s • f) (s*a)
  | prod {f g a b} : WordPair Θ χ f a → WordPair Θ χ g b → WordPair Θ χ (f * g) (a*b)

theorem WordPair.eigen {Θ : Γ → Module.End 𝕜 M} {χ : Γ → 𝕜}
    {K : Submodule 𝕜 M} {z : M} {u : Module.End 𝕜 M} {s : 𝕜}
    (h : WordPair Θ χ u s) (keep : ∀ i, Stable (Θ i) K)
    (act : ∀ i, Θ i z - χ i • z ∈ K) :
    Stable u K ∧ u z - s • z ∈ K := by
  induction h with
  | unit => exact ⟨fun _ h => h, by simp⟩
  | gen i => exact ⟨keep i, act i⟩
  | @add f g a b _ _ h k =>
    refine ⟨fun _ hx => K.add_mem (h.1 hx) (k.1 hx), ?_⟩
    rw [LinearMap.add_apply, add_smul, add_sub_add_comm]
    exact K.add_mem h.2 k.2
  | @scale r f a _ h =>
    refine ⟨fun _ hx => K.smul_mem r (h.1 hx), ?_⟩
    rw [LinearMap.smul_apply, mul_smul, ← smul_sub]
    exact K.smul_mem r h.2
  | @prod f g a b _ _ h k =>
    refine ⟨fun _ hx => h.1 (k.1 hx), ?_⟩
    have eq : (f*g) z - (a*b) • z = f (g z - b • z) + b • (f z - a • z) := by
      rw [Module.End.mul_apply, map_sub, map_smul, smul_sub, ← mul_smul, mul_comm b]
      abel
    rw [eq]
    exact K.add_mem (h.1 k.2) (K.smul_mem b h.2)

variable {I P Q : Type} [Fintype I] [DecidableEq I] [Fintype P] [Fintype Q]

/-- Data on localized chains in a single homological degree, with no
assumption that forming the coordinate quotient commutes with homology.
The variable a in Θ i j a indexes the power a+1 of the current variable. -/
structure Block (𝕜 M I P Q : Type) [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [Fintype I] [DecidableEq I] [Fintype P] [Fintype Q] where
  Z : Submodule 𝕜 M
  B : Submodule 𝕜 M
  C : I → P → Module.End 𝕜 M
  D : I × P → Module.End 𝕜 M
  Y : I → Q → Module.End 𝕜 M
  L : I → P → Module.End 𝕜 M
  R : I → Q → Module.End 𝕜 M
  Θ : I → I → ℕ → Module.End 𝕜 M
  coord_comm : ∀ i j b c v, C i b (C j c v) = C j c (C i b v)
  slice : ∀ t v, D t (C t.1 t.2 v) = C t.1 t.2 (D t v) + v
  slice_comm : ∀ t u : I × P, t ≠ u → ∀ v, D t (C u.1 u.2 v) = C u.1 u.2 (D t v)
  slice_nil : ∀ t, LocNil (D t)
  slice_cyc : ∀ t, Stable (D t) Z
  slice_bnd : ∀ t, Stable (D t) B
  coord_bnd : ∀ i b, Stable (C i b) B
  lower_comm : ∀ i j b c v, Y i b (Y j c v) = Y j c (Y i b v)
  lower_cyc : ∀ i b, Stable (Y i b) Z
  lower_cut : ∀ i b, Stable (Y i b) (B ⊔ discarded C)
  larger_minor : ∀ i b v, v ∈ Z → ∃ n : ℕ, (Y i b)^[n] v ∈ B ⊔ discarded C
  right_weyl : ∀ i j b v, L j b (C i b v) = C i b (L j b v) - if i = j then v else 0
  deriv_cut : ∀ j b, Stable (R j b) (B ⊔ discarded C)
  theta_bnd : ∀ i j a, Stable (Θ i j a) B
  theta_coord : ∀ i j a k b v, Θ i j a (C k b v) =
    C k b (Θ i j a v) + if j = k then C i b v else 0
  cartan : ∀ z, z ∈ Z → ∀ i j a, Θ i j a z + ((∑ b, L j b (C i b z)) +
         (∑ b, R j b (Y i b z))) ∈ B

namespace Block
variable (F : Block 𝕜 M I P Q)

def theta (t : I × I × ℕ) := F.Θ t.1 t.2.1 t.2.2
def chi (_F : Block 𝕜 M I P Q) (t : I × I × ℕ) : 𝕜 :=
    if t.1 = t.2.1 then (Fintype.card P : 𝕜) else 0

theorem keep (t : I × I × ℕ) :
    Stable (F.theta t) (F.B ⊔ discarded F.C) := by
  obtain ⟨i,j,a⟩ := t
  apply preserve_sum F.B (fun u : I × P => F.C u.1 u.2) _ Finset.univ (F.theta_bnd i j a)
  rintro ⟨k,b⟩ _ v
  change F.Θ i j a (F.C k b v) ∈ F.B ⊔ discarded F.C
  rw [F.theta_coord]
  apply Submodule.mem_sup_right
  apply Submodule.add_mem _ (coord_discarded ..)
  split
  · exact coord_discarded ..
  · exact Submodule.zero_mem _

variable [CharZero 𝕜]

/-- The determinant character of the pivot rank is forced by a
nonboundary cycle, even for an empty set of pivot or remaining columns. -/
theorem force (nonzero : ∃ z ∈ F.Z, z ∉ F.B) :
    ∃ z ∈ F.Z, z ∉ F.B ⊔ discarded F.C ∧ ∀ t,
      F.theta t z - F.chi t • z ∈ F.B ⊔ discarded F.C := by
  have s := survive F.B F.Z (fun t : I × P => F.C t.1 t.2) F.D F.slice
    (fun t u => F.coord_comm t.1 u.1 t.2 u.2) F.slice_comm
    (fun t => F.coord_bnd t.1 t.2) F.slice_bnd F.slice_cyc F.slice_nil nonzero Finset.univ
  obtain ⟨z,hz,out,h⟩ := joint_kernel (K := F.B ⊔ discarded F.C)
    (fun t : I × Q => F.Y t.1 t.2)
    (fun t u => F.lower_comm t.1 u.1 t.2 u.2)
    (fun t => F.lower_cut t.1 t.2) (fun t => F.lower_cyc t.1 t.2)
    (fun t => F.larger_minor t.1 t.2) s Finset.univ
  exact ⟨z,hz,out,fun t => trace_character F.B F.C F.L F.Y F.R F.Θ z F.right_weyl
    F.deriv_cut (fun i b => h (i,b) (Finset.mem_univ _)) (F.cartan z hz)
    t.1 t.2.1 t.2.2⟩

/-- Given word separation on the quotient of chains by the lower pivot
coordinates, every cycle in this localized block is a boundary. -/
theorem exact_of_separation
    (sep : ∀ z ∈ F.Z, ∃ u, WordPair F.theta F.chi u 1 ∧ u z ∈ discarded F.C) :
    F.Z ≤ F.B := by
  intro x hx
  by_contra hn
  obtain ⟨z,hz,out,e⟩ := F.force ⟨x,hx,hn⟩
  obtain ⟨u,word,ann⟩ := sep z hz
  have h := (word.eigen F.keep e).2
  rw [one_smul] at h
  exact out ((Submodule.sub_mem_iff_right _ (Submodule.mem_sup_right ann)).mp h)
end Block
end HaefligerThurston.Rank
