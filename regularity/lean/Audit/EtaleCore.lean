import Uniform.Question

/-! Exactness of the raw germ quotient and its final topology. -/
noncomputable section
namespace RegularityProfile.Audit
open scoped Topology
open Filter

variable [Regularity] {n : ℕ}

theorem same_equivalence (n : ℕ) : Equivalence (@same _ n) := by
  refine ⟨fun _ => ⟨rfl, EventuallyEq.rfl⟩, ?_, ?_⟩
  · rintro a b ⟨e, h⟩
    exact ⟨e.symm, e ▸ h.symm⟩
  · rintro a b c ⟨e, h⟩ ⟨e', h'⟩
    exact ⟨e.trans e', h.trans (e.symm ▸ h')⟩

/-- The generated quotient relation adds no identifications. -/
theorem quot_mk_eq (a b : Sample n) :
    Quot.mk same a = Quot.mk same b ↔ same a b :=
  ⟨fun h => (same_equivalence n).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

theorem germ_eq {f g : Chart n} {x y : E n} {h : x ∈ f.val.source}
    {j : y ∈ g.val.source} :
    germ f x h = germ g y j ↔ x = y ∧ f.val =ᶠ[𝓝 x] g.val :=
  quot_mk_eq ⟨f, x, h⟩ ⟨g, y, j⟩

theorem represent (a : Arrow n) :
    ∃ (f : Chart n) (x : E n) (h : x ∈ f.val.source), germ f x h = a := by
  obtain ⟨⟨f, x, h⟩, rfl⟩ := Quot.exists_rep a
  exact ⟨f, x, h, rfl⟩

@[simp] theorem source_germ (f : Chart n) (x : E n) (h : x ∈ f.val.source) :
    source (germ f x h) = x := rfl

@[simp] theorem target_germ (f : Chart n) (x : E n) (h : x ∈ f.val.source) :
    target (germ f x h) = f.val x := rfl

@[simp] theorem source_identity (x : E n) : source (identity x) = x := rfl

@[simp] theorem target_identity (x : E n) : target (identity x) = x := rfl

def sheet (f : Chart n) (x : f.val.source) : Arrow n := germ f x.val x.property

theorem sheet_continuous (f : Chart n) : Continuous (sheet f) :=
  (continuous_quot_mk (r := @same _ n)).comp
    (continuous_sigmaMk («σ» := fun g : Chart n => ↥g.val.source) (i := f))

theorem continuous_on_sheets {Y : Type} [TopologicalSpace Y] {F : Arrow n → Y} :
    Continuous F ↔ ∀ f : Chart n, Continuous (fun x => F (sheet f x)) := by
  rw [(isQuotientMap_quot_mk (r := @same _ n)).continuous_iff, continuous_sigma_iff]
  rfl

theorem continuous_source : Continuous (source (n := n)) :=
  continuous_on_sheets.mpr fun _ => continuous_subtype_val

theorem continuous_target : Continuous (target (n := n)) :=
  continuous_on_sheets.mpr fun f => continuousOn_iff_continuous_domRestrict.mp f.val.continuousOn

theorem continuous_identity : Continuous (identity (n := n)) :=
  (sheet_continuous (trivial n)).comp
    (continuous_id.subtype_mk fun x => Set.mem_univ x)

end RegularityProfile.Audit
