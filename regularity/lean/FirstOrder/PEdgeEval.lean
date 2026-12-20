import FirstOrder.PMatrix

/-! Evaluation of a horizontal edge boundary on one matching. -/
namespace HTFirst.Horizontal
open FiniteOrderTools.Assembly

private theorem endpoint_eval {T G : Type} [AddCommGroup G]
    (D : Horizontal T) {U : Set T} {p : T → T} (hp : Set.InjOn p U)
    (inc : ∀ e ∈ U, e ∈ D.incoming (p e)) (x : T → G) (u : T) :
    (∑ e ∈ D.incoming u, Finsupp.single (p e) (1 : ℤ) u • clip U x e) =
      Function.extend (fun e : ↥U => p e) (fun e => x e) 0 u := by
  classical
  have hinj : Function.Injective (fun e : ↥U => p e) :=
    fun a b h => Subtype.ext (hp a.property b.property h)
  by_cases hu : ∃ e : ↥U, p e = u
  · obtain ⟨e, rfl⟩ := hu
    rw [hinj.extend_apply, Finset.sum_eq_single (e : T)]
    · simp [clip_apply, e.property]
    · intro i _ hi
      by_cases hiU : i ∈ U
      · have hne : p i ≠ p e := fun h => hi (hp hiU e.property h)
        simp [hne]
      · simp [clip_apply, hiU]
    · exact fun h => (h (inc e e.property)).elim
  · rw [Function.extend_apply' _ _ _ hu, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hiU : i ∈ U
    · have hne : p i ≠ u := fun h => hu ⟨⟨i, hiU⟩, h⟩
      simp [hne]
    · simp [clip_apply, hiU]

/-- In a matching, gathering the clipped edge rows subtracts the source
extension from the target extension. -/
theorem edge_eval {T G : Type} [AddCommGroup G] (D : Horizontal T)
    {U : Set T} {s t : T → T}
    (rows : ∀ e ∈ U, D.row e = Finsupp.single (t e) 1 - Finsupp.single (s e) 1)
    (hne : ∀ e ∈ U, t e ≠ s e) (hs : Set.InjOn s U) (ht : Set.InjOn t U)
    (x : T → G) :
    D.gather (clip U x) =
      Function.extend (fun e : ↥U => t e) (fun e => x e) 0 -
      Function.extend (fun e : ↥U => s e) (fun e => x e) 0 := by
  classical
  have it (e : T) (he : e ∈ U) : e ∈ D.incoming (t e) := by
    apply D.covers
    rw [rows e he]
    simp [(hne e he).symm]
  have isrc (e : T) (he : e ∈ U) : e ∈ D.incoming (s e) := by
    apply D.covers
    rw [rows e he]
    simp [hne e he]
  funext u
  rw [gather_apply, Pi.sub_apply, ← endpoint_eval D ht it x u,
    ← endpoint_eval D hs isrc x u, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ U
  · rw [rows e he, Finsupp.sub_apply, sub_smul]
  · simp [clip_apply, he]

end HTFirst.Horizontal
