import HopfMaps

/-!
# The actual formal input T⁴ χ u

The transition from one to zero takes place between support levels
s₀/2 and s₀. Thus χ is one on a neighborhood of the unit ball at
every width. The vector field uses the formal undifferentiated jet.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Input
open Sharp WeightedCE.Grading MvPolynomial

variable (ι : Type) [Fintype ι] [DecidableEq ι]
  {s₀ s t : ℝ} (hs : 0 < s₀) {j d N : ℕ}

def χ : Width.Ring ι := Width.cutoff ι (show s₀/2 < s₀ by linarith)

lemma neighborhood (p : Width.Param) :
    ∃ r : ℝ, 1 < r ∧ ∀ x : Smooth.Space ι, dist x 0 ≤ r →
      Width.ev p x (χ ι hs).val = 1 := by
  refine ⟨Width.rad (s₀/2) p, ?_, fun x hx => Width.cutoff_one (by linarith) _ p x hx⟩
  rw [Width.rad]
  exact lt_add_of_pos_right _ (mul_pos (by linarith) p.property.1)

lemma support (h : s₀ ≤ s) : χ ι hs ∈ Width.ideal ι s := by
  have e : χ ι hs ∈ Width.ideal ι s₀ :=
    (Width.plateau ι (show 0 ≤ s₀/2 by linarith) (show s₀/2 < s₀ by linarith)).outer
  rcases h.eq_or_lt with rfl|h
  · exact e
  · exact (Width.plateau ι hs.le h).sub e

def polynomial {A : Type} [CommRing A] [Algebra ℚ A] {I : Ideal A} {u : A}
    (hu : u ∈ I) (a : Fin j) :
    Jets.fields ι (Jets.lifted I (Jets.Variables ι (Fin j × ι))) :=
  ⟨fun i => C u * X ((a,i),0),by
    intro i
    let K := Jets.lifted I (Jets.Variables ι (Fin j × ι))
    have hc : C u ∈ K := Ideal.mem_map_of_mem C hu
    exact K.mul_mem_right (X ((a,i),0)) hc⟩

def field (h : s₀ ≤ s) (a : Fin j) : (Width.system ι).field (Fin j × ι) s :=
  polynomial ι (support ι hs h) a

abbrev grading (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) (s : ℝ) :=
  Laurent.grading ((Width.system ι).region (Fin j × ι) s)

def term (h : s₀ ≤ s) (a : Fin j) :=
  Laurent.pure ((Width.system ι).region (Fin j × ι) s) 4 (field ι hs h a)

lemma homogeneous (h : s₀ ≤ s) (a : Fin j) : term ι hs h a ∈ (grading ι j s).G 4 :=
  ⟨field ι hs h a,rfl⟩

lemma kept (h : s₀ ≤ s) (a : Fin j) (hN : 4 < N) :
    (grading ι j s).mask N (term ι hs h a) = term ι hs h a := by
  have e : (grading ι j s).mask N (term ι hs h a) =
      if (4:ℤ) < N then term ι hs h a else 0 :=
    mask_pure N (⟨4,_,homogeneous ι hs h a⟩ : Slot (grading ι j s))
  rw [e, ite_eq_left (by omega)]

/-- A single weight-four term in the genuine jet band. -/
def symbol (h : s₀ ≤ s) (a : Fin j) (hd : d ≤ 4) (hN : 4 < N) :
    Jet ι j s d N :=
  ⟨term ι hs h a, Submodule.mem_map.mpr
    ⟨_,pure_lower (by omega : (d:ℤ) ≤ 4) (homogeneous ι hs h a),kept ι hs h a hN⟩⟩

abbrev source (hN : 4 < N) : Jet ι 1 s₀ 4 (N+1) :=
  symbol ι hs le_rfl 0 le_rfl (by omega)

abbrev atOne (h : s₀ < t) (hN : 4 < N) : Jet ι 1 t 2 (N+1) :=
  symbol ι hs h.le 0 (by decide) (by omega)

abbrev atTwo (h : s₀ < t) (hN : 4 < N) (i : Fin 2) : Jet ι 2 t 2 (N+1) :=
  symbol ι hs h.le i (by decide) (by omega)

lemma first_source (h : s₀ < t) (hN : 4 < N) :
    first ι hs.le h N (source ι hs hN) = atOne ι hs h hN := by
  apply Slice.incl_injective
  let R := (Width.system ι)
  let C := R.jcollar (Fin 1 × ι) hs.le h
  change (grading ι 1 t).mask (N+1:ℕ)
    (Laurent.includeSeries (R.region (Fin 1 × ι) t) (R.region (Fin 1 × ι) s₀) C.sub
      (Laurent.pure _ 4 (field ι hs le_rfl (0 : Fin 1)))) = term ι hs h.le (0 : Fin 1)
  rw [Laurent.inc_pure]
  exact kept ι hs h.le (0 : Fin 1) (N:=N+1) (by omega)

end HaefligerThurston.Hopf.Input
