import GermStringsRealization

/-! Face identities for the adjacent-arrow diagrams, by transfer along
the degreewise homeomorphisms. -/

noncomputable section
namespace HaefligerThurston.Geometric
open scoped Topology
namespace Nerve

variable {k m : ℕ}


def FaceIdentities (D : Diagram) : Prop :=
  ∀ (k : ℕ) (i : Fin (k+3)) (j : Fin (k+2)) (z : D.obj (k+2)),
    D.face k (j.predAbove i) (D.face (k+1) (i.succAbove j) z) =
      D.face k j (D.face (k+1) i z)

theorem Alignment.identities {D D' : Diagram} (e : Alignment D D') (h : FaceIdentities D) :
    FaceIdentities D' := by
  intro k i j z
  obtain ⟨x,rfl⟩ := (e.level (k+2)).surjective z
  rw [←e.commutes,←e.commutes,←e.commutes,←e.commutes,h]

theorem germ_faces (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FaceIdentities (composable E) :=
  (germAlignment E).identities fun _ => gamma_faces

theorem group_faces (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    FaceIdentities (powers G) :=
  (groupAlignment G).identities fun _ => bar_faces

end Nerve
end HaefligerThurston.Geometric
