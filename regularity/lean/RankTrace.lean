import RankMaximal

/-! The current character forced by a nonzero class before localization. -/
noncomputable section
namespace HaefligerThurston.Rank
open Module Matrix
variable {M A R J : Type} [AddCommGroup M] [Module ℝ M] [CommRing A]
  [Fintype J] [DecidableEq J] {r : ℕ}

omit [Module ℝ M] in
lemma split_columns (p : Fin r ↪ J) (f : J → M) :
    (∑ i, f (p i)) + (∑ j : Other p, f j.val) = ∑ j, f j := by
  let P := fun j => ∀ i, p i ≠ j
  let g : Fin r → {j // ¬P j} := fun i => ⟨p i,fun h => h i rfl⟩
  have gi : Function.Injective g := fun _ _ h => p.injective (congrArg Subtype.val h)
  have gs : Function.Surjective g := by
    rintro ⟨j,h⟩
    unfold P at h
    push Not at h
    obtain ⟨i,e⟩ := h
    exact ⟨i,Subtype.ext e⟩
  have e := Fintype.sum_equiv (Equiv.ofBijective g ⟨gi,gs⟩) (fun i => f (p i))
      (fun j => f j.val) (fun _ => rfl)
  rw [e,add_comm]
  exact Fintype.sum_subtype_add_sum_subtype P f

namespace Weyl
variable [DecidableEq R] [Fintype R] (W : Weyl R J A M) (p : Pivot R J r)

lemma keep_theta (i j : Other p.row) (a : ℕ) :
    Stable (W.theta i.val j.val a) (W.K p) := by
  apply sat_stable _ _ (as_functions (W.lowerComm p i.val j a).1)
  apply preserve_sum W.B (W.coords p) _ Finset.univ (W.theta_bnd _ _ _)
  rintro ⟨k,b⟩ _ v
  change W.theta i.val j.val a (W.φ (W.y k.val (p.col b)) v) ∈ W.B ⊔ discarded (W.C p)
  rw [W.action]
  apply Submodule.mem_sup_right
  apply Submodule.add_mem _ (coord_discarded (W.C p) k b _)
  split
  · exact coord_discarded (W.C p) i b _
  · exact Submodule.zero_mem _

lemma keep_deriv (j : Other p.row) (b : Other p.col) :
    Stable (W.deriv j.val b.val) (W.K p) := by
  apply sat_stable _ _ (as_functions (W.derivComm p j b.val))
  apply stable_cut (X:=W.coords p) (W.deriv_bnd _ _) Finset.univ
  rintro ⟨i,c⟩ _ v
  unfold coords C
  rw [W.right,ite_eq_right (fun he => b.property c he.2.symm),sub_zero]

abbrev actionFamily (k : Other p.row × Other p.row × ℕ) :=
  W.theta k.1.val k.2.1.val k.2.2
def character (k : Other p.row × Other p.row × ℕ) : ℝ :=
  if k.1=k.2.1 then r else 0

lemma get_trace (v : M) (hv : v ∈ W.Z) (nil : ∀ i b, W.Y p i b v ∈ W.K p)
    (k : Other p.row × Other p.row × ℕ) :
    W.actionFamily p k v - character p k • v ∈ W.K p := by
  let T := fun i j : Other p.row => W.theta i.val j.val
  let L := fun (i : Other p.row) (b : Fin r) => W.deriv i.val (p.col b)
  let Q := fun (i : Other p.row) (b : Other p.col) => W.deriv i.val b.val
  have eq : W.K p ⊔ discarded (W.C p) = W.K p := sup_eq_left.mpr (W.coord_included p)
  obtain ⟨i,j,a⟩ := k
  unfold actionFamily character
  rw [← eq]
  have e : Fintype.card (Fin r) = r := Fintype.card_fin _
  have hs := trace_character (W.K p) (W.C p) L (W.Y p) Q T v ?_ ?_ ?_ ?_ i j a
  rw [e] at hs
  exact hs
  · intro i j b x
    simp only [L,C,W.right,and_true,Subtype.ext_iff]
  · rw [eq];exact W.keep_deriv p
  · rw [eq];exact nil
  · intro i j a
    apply W.bnd_included p
    have he := W.cartan v hv i.val j.val a
    rw [← split_columns p.col] at he
    exact he

theorem force (hn : ¬ W.Z ≤ W.B) :
    ∃ (s : ℕ) (q : Pivot R J s), ∃ v ∈ W.Z,
        v ∉ W.K q ∧ ∀ k, W.actionFamily q k v - character q k • v ∈ W.K q := by
  obtain ⟨s,q,live,high⟩ := largest W.φ W.y W.Z W.B hn
  obtain ⟨v,hv,hout,h⟩ := joint_kernel (K:=W.K q)
    (fun p : Other q.row × Other q.col => W.Y q p.1 p.2)
    (fun _ _ => as_functions (coefficient_commute ..))
    (fun _ => W.preserve_saturated q _)
    (fun _ => W.coord_cyc _)
    (fun p => W.minor_nil q high p.1 p.2)
    (W.survive_corner q live) Finset.univ
  exact ⟨s,q,v,hv,hout,W.get_trace q v hv (fun i b => h (i,b) (Finset.mem_univ _))⟩

end Weyl
end HaefligerThurston.Rank
