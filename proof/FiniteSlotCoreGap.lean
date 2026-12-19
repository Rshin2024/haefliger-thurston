import FiniteSlotCoreProjection

/-!
# A common compact model computes every nonempty sum of gaps
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Set Assembly
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement FreeAbelianGroup
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [IsEmpty J] [Finite W] {U K : Set E} {p n : ℕ} {D : System A E J}
  (H : J → AddSubgroup (FreeAbelianGroup W))

theorem gap_result (F : Exterior U) (hu : IsOpen U)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (low : Basis.AcyclicBelow (Interior.space U).complex p) :
    Computes (core W M U) (D.position H F.toSector U) p := by
  refine ⟨D.core_gap H F,?_⟩
  intro n hn
  refine ⟨D.gap_injective H F hu n,?_⟩
  apply ((into (D.core_gap H F)).map_surjective_iff n).mpr
  intro z hz
  cases n with
  | zero =>
    rw [columns_zero _ _ z ((D.position H F.toSector U).small _ hz.1)]
    exact ⟨0,AddSubgroup.zero_mem _,by rw [map_zero,sub_zero];exact AddSubgroup.zero_mem _⟩
  | succ n =>
    have h := D.read_split H F hu (fun j => isEmptyElim j) hz.1
    unfold split at h
    obtain ⟨v,hv,ev⟩ := h.project (D.read_cycle H F hz)
      (fun i a b => tail i a (b.trans_le hn)) (fun i a b => low i a (b.trans_le hn))
    let y := projection F hu z
    have hy : y ∈ (columns W (Interior.space U)).cycles (n+1) := by
      refine ⟨D.project_grade H F hu hz.1,?_⟩
      change (Interior.space U).d.comp (projection F hu z) = 0
      rw [D.project_d H F hu hz.1,show (slots E M).d.comp z = 0 from hz.2,projection,
        readGap,AddMonoidHom.comp_zero,AddMonoidHom.comp_zero]
    let g := push W (anchor M U)
    refine ⟨g.f y,⟨⟨y,hy.1,rfl⟩,(g.onCycles _ hy).2⟩,-writeGap F v,
      AddSubgroup.neg_mem _ (D.write_split H F hu (fun j => isEmptyElim j) hv),?_⟩
    have eb : (slots E M).d.comp (writeGap F v) = z - (push W (anchor M U)).f y := by
      rw [write_d,ev]
      change writeGap F (readGap F z - (F.product hu M).axis₁.linear.comp y) = _
      have es (x u : Col W (both F.gapped.model M)) :
          writeGap F (x-u) = writeGap F x - writeGap F u := map_sub
        (applyTo (F.gapped.embed M).linear) x u
      rw [es,D.write_read H F hz.1,write_axis]
    change (columns W (slots E M)).d (-writeGap F v) = (push W (anchor M U)).f y - z
    rw [map_neg,show (columns W (slots E M)).d (writeGap F v) = _ from eb,neg_sub]

variable [Finite I] {V : Rooms I E}

theorem compact_pile (T : Nest V K) (h : D.Allows V.total)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (low : Basis.AcyclicBelow (ordinary E).complex p) (m : ℕ) :
    Computes (core W M (T.layer 0)) (D.pile H T (periodic D.seam) m) p := by
  apply pile_result h
  intro i F
  have e (j) : (T.room 0).cell j ⊆ (T.center i).cell j :=
    subset_closure.trans (T.strict (show 0 < 4*i+2 by omega) j)
  exact (core_computes e low).trans (gap_result H F (T.center i).open_total tail
    ((T.center i).low low))

end HaefligerThurston.FiniteSlot.System
