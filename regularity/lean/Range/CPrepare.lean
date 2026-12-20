import Range.CChain
import Range.CStraight
import Range.CSmall
import Range.CShrink
import Range.CMoore

/-! # Uniformly supported marked Moore representatives -/

namespace HTRange
open FiniteOrderTools FiniteOrderTools.Placement.Linear FiniteTransport
open FiniteTransport.Box.Fold (send_mem)

variable {n r k p : ℕ} {M : Marks}

namespace C

/-- Subdivide only after compressing all the supports into the unit ball.
This makes the affine endpoint uniform on the entire finite chain. -/
theorem straighten (hr : 2 ≤ r) (z : (Y n r M Set.univ).C (k+1))
    (hz : (Y n r M Set.univ).bd k z = 0) :
    ∃ v : (Y n r M Set.univ).C (k+1), (∀ x ∈ v.support, StraightY x) ∧
      ∃ w, (Y n r M Set.univ).bd (k+1) w = v - z := by
  obtain ⟨u, hu, e, he⟩ := shrink z hz
  have du := MooreStep.cycle_of_boundary he.symm hz
  let D := affineY n r M Set.univ
  let H := movieY n r M hr
  obtain ⟨l,hl⟩ := divide_allTiny (p := k+1) (M := M) (n := n) (r := r) u
  have hs : ∀ x ∈ (D.divide (k+1) l u).support, UnitY x :=
    divide_mem D u l UnitY (fun x hx v =>
      (hu x hx).reparam (FiniteOrderTools.AffinePlot.bary v) (Box.affineContinuous v))
  obtain ⟨w, hw⟩ := straighten_cycle (k := k) D H u du l hl
    (fun x hx => movieY_false (x := x) hr hx)
  change (Y n r M Set.univ).C (k+1+1) at w
  refine ⟨H.send true (k+1) (D.divide (k+1) l u), ?_, w + e, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := send_mem H true _ _ hx
    exact straightY_end hr (hl y hy) (hs y hy)
  · change (Y n r M Set.univ).bd (k+1) w = _ at hw
    rw [map_add, hw, he]
    exact sub_add_sub_cancel (show (Y n r M Set.univ).C (k+1) from
      H.send true (k+1) (D.divide (k+1) l u)) u z

/-- Normalization is last. All maps used in it are vertex pullbacks, so the
straightened labels stay affine and keep the same supporting ball. -/
theorem prepare_chain (hr : 2 ≤ r) (z : (Y n r M Set.univ).C (k+1))
    (hz : (Y n r M Set.univ).bd k z = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : (Y n r M Set.univ).C (k+1),
      Moore (Y n r M Set.univ) v ∧ (∀ x ∈ v.support, Good c x) ∧
      ∃ w, (Y n r M Set.univ).bd (k+1) w = v - z := by
  obtain ⟨u, hu, e, he⟩ := straighten hr z hz
  have du := MooreStep.cycle_of_boundary he.symm hz
  obtain ⟨v,w,hw,hv,hg⟩ := moore_normalize (M := Y n r M Set.univ) StraightY
    (fun _ h v => h.pull v) u du hu
  obtain ⟨c,hc,h⟩ := common_bound v hg
  exact ⟨c,hc,v,hv,h,w + e, by rw [map_add, ← hw, he, sub_add_sub_cancel]⟩

end C

/-- Every positive-degree cycle in the marked model has a homologous Moore
representative satisfying the common placement estimates. -/
theorem prepare (hr : 2 ≤ r) (hp : 0 < p)
    (z : (Y n r M Set.univ).complex.cycles p) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : (Y n r M Set.univ).C p,
      Moore (Y n r M Set.univ) v ∧ (∀ x ∈ v.support, Good c x) ∧
      (Y n r M Set.univ).clean ((Y n r M Set.univ).insert p v) - z.val ∈
        (Y n r M Set.univ).complex.bounds p := by
  obtain _ | j := p
  · exact (Nat.lt_irrefl _ hp).elim
  let A := Y n r M Set.univ
  have he := Model.insert_extract (A.grade_le _ z.property.1)
  have hd : A.d z.val = 0 := z.property.2
  have hz : A.bd j (A.extract (j+1) z.val) = 0 := by
    apply A.insert_injective j
    rw [Model.insert_bd, he, hd, map_zero]
  obtain ⟨c,hc,v,hv,hg,w,hw⟩ := C.prepare_chain (M := M) (n := n) (r := r) hr _ hz
  refine ⟨c,hc,v,hv,hg,A.clean (A.insert (j+2) w),
    Model.clean_block (Model.insert_block _), ?_⟩
  change A.d (A.clean (A.insert (j+2) w)) = A.clean (A.insert (j+1) v) - z.val
  rw [← A.clean_d, ← Model.insert_bd, hw, map_sub, he, map_sub, Model.clean_grade z.property.1]

end HTRange
