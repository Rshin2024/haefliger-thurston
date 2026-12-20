import FiniteDirect.RecoveryLocalAtlas

/-!
# A single ambient extension for compatible facet germs

Correct one facet at a time. The correction factors through its retraction
and vanishes as a germ on every previously fitted incident facet. This
uses only the hypothesis on moving parameters in the intersection.
The ambient extensions may disagree away from the simplex.
-/

noncomputable section
namespace FiniteDirect.Recovery.LocalPatch

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport FiniteTransport.Box Filter
open scoped Topology ContDiff

variable {n k : ℕ}

/-- Add the discrepancy on the retracted facet. -/
def amend (l i : Fin (k+2)) (Φ : View n k) (ψ : Plaque.ChartMap n k) : View n k :=
  fun p =>
    let q := FiniteAtlasTools.ambient (dropIndex l i) p
    Φ p + (ψ q - Φ (FiniteAtlasTools.ambient i.succAbove q))

lemma amend_at (l i : Fin (k+2)) (Φ : View n k) (ψ : Plaque.ChartMap n k)
    (y : Edge k) (z : Model n) :
    amend l i Φ ψ (y.val.val,z) =
      Φ (y.val.val,z) + (ψ ((parameter l i y).val,z) - Φ ((project l i y).val.val,z)) :=
  rfl

lemma amend_face (l i : Fin (k+2)) (Φ : View n k) (ψ : Plaque.ChartMap n k)
    (a : Δ k) (z : Model n) :
    amend l i Φ ψ ((facePoint i a).val.val,z) = ψ (a.val,z) := by
  rw [amend_at, parameter_face, project_face, add_sub_cancel]

variable [FiniteDirect.Regularity] {u : Fin (k+2) → Cell n k}
    {l i j : Fin (k+2)} {a b : Δ k} {Φ : View n k} {ψ : Plaque.ChartMap n k}

lemma amend_regular (l i : Fin (k+2)) (hΦ : ContDiff ℝ FiniteDirect.order Φ)
    (hψ : ContDiff ℝ FiniteDirect.order ψ) :
    ContDiff ℝ FiniteDirect.order (amend l i Φ ψ) := by
  have h₁ := ambient_regular (n:=n) (dropIndex l i)
  have h₂ := ambient_regular (n:=n) i.succAbove
  exact hΦ.add ((hψ.comp h₁).sub (hΦ.comp (h₂.comp h₁)))

lemma amend_new (l : Fin (k+2)) (Φ : View n k)
    (hψ : ∀ᶠ p : Δ k × Model n in 𝓝 (a,0),
      ψ (p.1.val,p.2) = rep (u i) p.1 a p.2) :
    Fits u (amend l i Φ ψ) i a := by
  filter_upwards [hψ] with p hp
  rw [amend_face]
  exact hp

lemma amend_old (h : Matches u) (hi : l ≠ i) (hj : l ≠ j)
    (he : facePoint i a = facePoint j b)
    (hψ : ∀ᶠ p : Δ k × Model n in 𝓝 (a,0),
      ψ (p.1.val,p.2) = rep (u i) p.1 a p.2)
    (hΦ : Fits u Φ j b) :
    Fits u (amend l i Φ ψ) j b := by
  let A (p : Δ k × Model n) := parameter l i (facePoint j p.1)
  let B (p : Δ k × Model n) := parameter l j (project l i (facePoint j p.1))
  have ca : Continuous A :=
    (parameter_cont l i).comp ((face_cont j).comp continuous_fst)
  have cb : Continuous B :=
    (parameter_cont l j).comp ((project_cont l i).comp ((face_cont j).comp continuous_fst))
  have ea : A (b,0) = a := by
    dsimp only [A]
    rw [← he, parameter_face]
  have eb : B (b,0) = b := by
    dsimp only [B]
    rw [← he, project_face, he, parameter_face]
  have ta : Tendsto A (𝓝 (b,0)) (𝓝 a) := ea ▸ ca.tendsto (b,0)
  have tb : Tendsto B (𝓝 (b,0)) (𝓝 b) := by
    have hb := cb.tendsto (b,0)
    rw [eb] at hb
    exact hb
  have tz : Tendsto Prod.snd (𝓝 (b,(0:Model n))) (𝓝 0) := continuous_snd.tendsto _
  have hmatch := (ta.prodMk_nhds (tb.prodMk_nhds tz)).eventually (h i j a b he)
  filter_upwards [hΦ, (ta.prodMk_nhds tz).eventually hψ,
    (tb.prodMk_nhds tz).eventually hΦ, hmatch] with p hold hnew hprev hm
  have eq : facePoint i (A p) = facePoint j (B p) := projected_face hi hj p.1
  have hcancel : ψ ((A p).val,p.2) = Φ ((facePoint i (A p)).val.val,p.2) := by
    rw [eq]
    exact hnew.trans ((hm eq).trans hprev.symm)
  rw [amend_at]
  change Φ ((facePoint j p.1).val.val,p.2) +
    (ψ ((A p).val,p.2) - Φ ((facePoint i (A p)).val.val,p.2)) = _
  rw [hcancel, sub_self, add_zero]
  exact hold

/-- The extension is simultaneous on the finite family of all incident
facets. No regularity beyond the given positive order is used. -/
theorem extend_faces (h : Matches u) (x : Edge k) :
    ∃ Φ : View n k, ContDiff ℝ FiniteDirect.order Φ ∧
      ∀ (i : Fin (k+2)) (a : Δ k), facePoint i a = x → Fits u Φ i a := by
  classical
  obtain ⟨l,hl⟩ := anchor x
  have aux (s : Finset (Fin (k+2))) :
      ∃ Φ : View n k, ContDiff ℝ FiniteDirect.order Φ ∧
        ∀ i ∈ s, ∀ a, facePoint i a = x → Fits u Φ i a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,contDiff_const,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨Φ,hΦ,hprev⟩ := ih
      by_cases hinc : ∃ a, facePoint i a = x
      · obtain ⟨a,ha⟩ := hinc
        obtain ⟨ψ,hψ,hnew⟩ := representation (u i) a
        refine ⟨amend l i Φ ψ, amend_regular l i hΦ hψ, ?_⟩
        intro j hj b hb
        rcases Finset.mem_insert.mp hj with heq | hj
        · subst j
          have e := face_injective i (hb.trans ha.symm)
          subst b
          exact amend_new l Φ hnew
        · exact amend_old h (hl i a ha) (hl j b hb) (ha.trans hb.symm) hnew
            (hprev j hj b hb)
      · refine ⟨Φ,hΦ,?_⟩
        intro j hj b hb
        rcases Finset.mem_insert.mp hj with heq | hj
        · subst j
          exact False.elim (hinc ⟨b,hb⟩)
        · exact hprev _ hj _ hb
  obtain ⟨Φ,hΦ,e⟩ := aux Finset.univ
  exact ⟨Φ,hΦ,fun i => e i (Finset.mem_univ i)⟩

end FiniteDirect.Recovery.LocalPatch
