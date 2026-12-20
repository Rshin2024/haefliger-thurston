import Family.MManyDefs

/-! A single torus of infinite order from a linearly independent family. -/
noncomputable section
namespace HTFamily.M
variable {d : ℕ}

theorem strong_of_family (h : Many.IndependentFamily d) : Strong d := by
  intro δ hδ
  obtain ⟨F,G,hs,hi⟩ := h δ hδ
  let b : Many.Branch := fun _ => false
  refine ⟨F b,G b,(hs b).1,(hs b).2.1,(hs b).2.2,?_⟩
  rintro ⟨k,w,m,C,hm,a,c,u,hb,he⟩
  have ht : Function.Injective (fun _ : Fin 1 => b) := fun _ _ _ => Subsingleton.elim _ _
  apply hi 1 (fun _ => b) ht (fun _ => (m:ℤ)) 0 (Int.natCast_ne_zero.mpr hm.ne') k w C
  refine ⟨a,c,u,hb,?_⟩
  simpa only [Fin.sum_univ_one] using he

/-- An ordinary filling has a natural control bound and multiplier one. -/
lemma bounds_torsion {f g : D d} (h : Bounds f g) : Torsion f g := by
  obtain ⟨k,C,a,b,c,w,hu,he⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_ge C
  have up {u : D d} (h : ctrl C u) : ctrl n u :=
    ⟨h.1.mono hn hn, h.2.mono hn hn⟩
  refine ⟨k,w,1,n,Nat.zero_lt_one,a,b,c,fun i =>
    ⟨up (hu i).1, up (hu i).2.1, up (hu i).2.2⟩, ?_⟩
  simpa only [Nat.cast_one, one_smul] using he

theorem conclusion_of_strong (h : Strong d) : Conclusion d := by
  intro δ hδ
  obtain ⟨f,g,hf,hg,hs,ht⟩ := h δ hδ
  exact ⟨f,g,hf,hg,hs,fun hb => ht (bounds_torsion hb)⟩

end HTFamily.M

