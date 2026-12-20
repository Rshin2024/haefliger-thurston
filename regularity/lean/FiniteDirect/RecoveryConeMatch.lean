import FiniteDirect.Recovery

/-!
# Matching transverse germs along common faces

The ordinary simplicial equations hold after restricting both variables
to a common subface. A continuous retraction of the first incident
facet back to that subface allows one neighborhood at the common point
to control every nearby pair representing the same boundary point.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur FiniteGerms
open FiniteTransport FiniteTransport.Box Filter
open scoped Topology

variable {n k : ℕ}

/-- The ordinary face identities for the facets of a (k+2)-simplex. -/
def Compatible (u : Fin (k+3) → Cell n (k+1)) : Prop :=
  ∀ (i : Fin (k+3)) (v : Fin (k+2)),
    Box.pull v.succAbove (u i) =
      Box.pull (v.predAbove i).succAbove (u (i.succAbove v))

omit [FiniteDirect.Regularity] in
theorem common_point (i : Fin (k+3)) (v : Fin (k+2))
    {a b : Δ (k+1)} (e : facePoint i a = facePoint (i.succAbove v) b) :
    ∃ c : Δ k, a = Hur.insert v c ∧ b = Hur.insert (v.predAbove i) c := by
  have h : Hur.insert i a = Hur.insert (i.succAbove v) b := congrArg Subtype.val e
  have ha : a.val v = 0 := by
    rw [← insert_other i a v,h,insert_zero]
  obtain ⟨c,rfl⟩ := insert_of_zero v a ha
  refine ⟨c,rfl,insert_injective (i.succAbove v) ?_⟩
  exact h.symm.trans (insert_swap i v c).symm

omit [FiniteDirect.Regularity] in
/-- The left inverse need not be an order map. Its affine extension is
used only as a continuous map on parameters. -/
theorem face_retraction (v : Fin (k+2)) :
    ∃ r : Δ (k+1) → Δ k, Continuous r ∧ ∀ c, r (Hur.insert v c) = c := by
  let d := Function.invFun v.succAbove
  have hd : d ∘ v.succAbove = id :=
    funext (Function.leftInverse_invFun (Fin.succAbove_right_injective (p:=v)))
  refine ⟨stdSimplex.map d,stdSimplex.continuous_map _,?_⟩
  intro c
  change stdSimplex.map d (stdSimplex.map v.succAbove c) = _
  rw [stdSimplex.map_comp_apply,hd,stdSimplex.map_id_apply]

theorem matched_distinct {u : Fin (k+3) → Cell n (k+1)} (h : Compatible u)
    (i : Fin (k+3)) (v : Fin (k+2)) (c : Δ k) :
    ∀ᶠ p : Δ (k+1) × Δ (k+1) × Model n in
      𝓝 (Hur.insert v c,Hur.insert (v.predAbove i) c,0),
      facePoint i p.1 = facePoint (i.succAbove v) p.2.1 →
        rep (u i) p.1 (Hur.insert v c) p.2.2 =
        rep (u (i.succAbove v)) p.2.1 (Hur.insert (v.predAbove i) c) p.2.2 := by
  have e : Box.EqOn (center n)
      (restrictData v.succAbove (rep (u i)))
      (restrictData (v.predAbove i).succAbove (rep (u (i.succAbove v)))) :=
    ofData_eq.mp (h i v)
  obtain ⟨r,hr,he⟩ := face_retraction v
  let F := fun p : Δ (k+1) × Δ (k+1) × Model n => (r p.1,c,p.2.2)
  have hF : Continuous F :=
    (hr.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd.snd)
  have hf : Tendsto F (𝓝 (Hur.insert v c,Hur.insert (v.predAbove i) c,0))
      (𝓝 (c,c,0)) := by
    have hv := hF.tendsto (Hur.insert v c,Hur.insert (v.predAbove i) c,0)
    simpa only [F,he] using hv
  have hu := hf.eventually (e c 0 (Set.mem_singleton _))
  filter_upwards [hu] with p hp hsame
  obtain ⟨w,hw₁,hw₂⟩ := common_point i v hsame
  change rep (u i) (Hur.insert v (r p.1)) (Hur.insert v c) p.2.2 =
    rep (u (i.succAbove v)) (Hur.insert (v.predAbove i) (r p.1))
      (Hur.insert (v.predAbove i) c) p.2.2 at hp
  rw [hw₁,he] at hp
  rw [hw₁,hw₂]
  exact hp

theorem Compatible.matches {u : Fin (k+3) → Cell n (k+1)} (h : Compatible u) :
    Matches u := by
  intro i j a b e
  by_cases hj : j = i
  · subst j
    have hab := insert_injective i (show Hur.insert i a = Hur.insert i b from congrArg Subtype.val e)
    subst b
    apply Eventually.of_forall
    intro p he
    have hp : p.1 = p.2.1 := insert_injective i (congrArg Subtype.val he)
    rw [hp]
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨c,rfl,rfl⟩ := common_point i v e
  exact matched_distinct h i v c

end FiniteDirect.Recovery
