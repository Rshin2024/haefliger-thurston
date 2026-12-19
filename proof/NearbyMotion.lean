import NearbyLaw

/-! Restrict the three automorphisms of a replacement trace to
conjugations by maps smoothly isotopic to the identity. -/
noncomputable section
namespace HaefligerThurston.Nearby
open Rapid Shifts Filter Metric Set Topology Local Slots Summation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem source (p : Preserved (scale E)) (l : Word (scale E).K) (hl : val l = 1) :
    ∃ (g : Diff E) (q : Initial E l.length), Isotopic g ∧
      (∀ k < l.length, tail (q.a k) = (p.act g (entry l k).1).val) ∧
      (∀ k < l.length, tail (q.b k) = (p.act g (entry l k).2).val) := by
  choose a ha ea using fun k => (scale E).out (entry l k).1
  choose b hb eb using fun k => (scale E).out (entry l k).2
  obtain ⟨r,hr⟩ := bound_columns (fun k => scale_iff.mp (ha k)) l.length
  obtain ⟨s,hs⟩ := bound_columns (fun k => scale_iff.mp (hb k)) l.length
  obtain ⟨g,path,_,iso,_,_,hg,_⟩ := compress_affine (max r s) (0:E)
    (V:=closedBall (0:E) 1) (closedBall_mem_nhds _ zero_lt_one)
  have hp := hg.mono_left (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))
  have va (k : ℕ) := shifted_projection p g a k (entry l k).1 (congrArg Subtype.val (ea k)).symm
  have vb (k : ℕ) := shifted_projection p g b k (entry l k).2 (congrArg Subtype.val (eb k)).symm
  have he : tail (rowProduct (shifted g a) (shifted g b) l.length) =
      tail (fun _ => (1:Diff E)) := by
    let α := (scale E).K.subtype.comp (p.act g).toMonoidHom
    have u : α (val l) = 1 := by rw [hl,map_one]
    rw [val_run,map_run] at u
    rw [tail_product]
    change _ = (1:Tail (Diff E))
    refine (run_congr (fun k _ => ?_)).trans u
    rw [va,vb,map_commutatorElement]
    rfl
  exact ⟨g,⟨shifted g a,shifted g b,hr.shift (hp.mono_left
    (closedBall_subset_closedBall (le_max_left _ _))),hs.shift (hp.mono_left
    (closedBall_subset_closedBall (le_max_right _ _))),tail_eq.mp he⟩,
    ⟨path,_,iso⟩,fun k _ => va k,fun k _ => vb k⟩


def motions (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :=
  {T : MulAut (scale E).K | ∃ g : Diff E, Isotopic g ∧ T = preserved.act g}

theorem lift_motion {A : Type} [AddCommGroup A] {c : Diff E → Diff E → A} {ε : ℝ}
    (a : Law ε c) (T : MulAut (scale E).K) (h : T ∈ motions E) :
    Nonempty (Scale.Prism c T) := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨f,hf⟩ := a.lift hg
  refine ⟨⟨fun y => g*y*g⁻¹,f,?_,?_⟩⟩
  · intro x
    obtain ⟨u,_,rfl⟩ := (scale E).out x
    rfl
  · exact (scale E).uniform (fun u v hu hv => hf u v (scale_iff.mp hu) (scale_iff.mp hv))

theorem layout (hn : 2 ≤ Module.finrank ℝ E) (b : ℕ) :
    ∃ B : Box (scale E) E, B.small = arrays (closedBall (0:E) b) ∧
      Isotopic B.R ∧ Isotopic B.T ∧ Isotopic B.J := by
  obtain ⟨W⟩ := Factor.Concrete.splitting E
  obtain ⟨R,hR,hf⟩ := grid_factors W b
  obtain ⟨L,hL,hc,a,v,j,_⟩ := charts_of_dimension hn
    (isCompact_closedBall (0:E) (R:ℝ)) (convex_closedBall ..)
  have e : closedBall (0:E) b ⊆ L.region := by
    rw [hL]; exact closedBall_subset_closedBall (Nat.cast_le.mpr hR)
  rw [←hL] at hf
  exact ⟨hc.box e hf,rfl,a,v,j⟩

end HaefligerThurston.Nearby
