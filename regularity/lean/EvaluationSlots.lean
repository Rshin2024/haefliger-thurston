import EvaluationLaw
/-!
# Differential substitutions between the actual one- and two-input bands
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Jets Polynomial
variable (ι : Type) [Fintype ι] [DecidableEq ι]

abbrev A (j : ℕ) := MvPolynomial (Variables ι (Fin j × ι)) (Width.Ring ι)
@[reducible] def coeffRing (j : ℕ) : CommRing (A ι j) :=
  @AddMonoidAlgebra.commRing (Width.Ring ι) (Variables ι (Fin j × ι) →₀ ℕ) _ _
attribute [local instance] coeffRing
abbrev D (j : ℕ) := Jets.chart (Width.chart ι) (Fin j × ι)
abbrev I (j : ℕ) (s : ℝ) : Ideal (A ι j) :=
  lifted (A:=Width.Ring ι) (Width.ideal ι s) (Variables ι (Fin j × ι))
abbrev S (j : ℕ) (s : ℝ) : Sharp.Region (D ι j) (fields ι (I ι j s)) :=
  (Width.system ι).region (Fin j × ι) s
abbrev packed (j : ℕ) (s : ℝ) (a N : ℕ) := Poly.polynomial (S ι j s) a N

def includeWidth (j : ℕ) : DiffMap (Width.chart ι) (D ι j) where
  hom := MvPolynomial.C
  d _ _ := (Jets.extend_C _ _ _).symm
  coord _ := rfl

def coefficients (j : ℕ) : DiffMap (Width.chart ι) (Poly.poly (D ι j)) :=
  (Poly.embed (D ι j)).comp (includeWidth ι j)

variable {ι} {s₀ s t : ℝ} {j a N : ℕ}

def raw (ι : Type) [Fintype ι] [DecidableEq ι] (a : Fin j) : ι → (A ι j)[X] :=
  fun i => C (MvPolynomial.X ((a,i),0))

def cut (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) (hs : 0 < s₀) : (A ι j)[X] :=
  C (MvPolynomial.C (Input.χ ι hs))

def symbol (ι : Type) [Fintype ι] [DecidableEq ι] (hs : 0 < s₀) (a : Fin j) : ι → (A ι j)[X] :=
  (X^4 : (A ι j)[X]) • (cut ι j hs • raw ι a)

lemma packed_symbol (hs : 0 < s₀) (h : s₀ ≤ s) (k : Fin j) (hd : a ≤ 4) (hn : 4 < N) :
    packed ι j s a N (Input.symbol ι hs h k hd hn) = symbol ι hs k := by
  funext i
  apply (Poly.pack_pure (S ι j s) 4 (Input.field ι hs h k) i).trans
  change C (MvPolynomial.C (Input.χ ι hs) * MvPolynomial.X ((k,i),(0 : ι → ℕ))) * X^4 =
    X^4 * (C (MvPolynomial.C (Input.χ ι hs)) * C (MvPolynomial.X ((k,i),(0 : ι → ℕ))))
  rw [map_mul,mul_comm]

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

def slot (s : ℝ) (V : ι → (A ι 2)[X]) :
    Poly.Sub (D ι 1) (D ι 2) (I ι 1 s) (I ι 2 s) where
  φ := substitute (coefficients ι 2) (fun p : Fin 1 × ι => V p.2)
  support _ h := Evaluation.support (coefficients ι 2) _
    (I:=Width.ideal ι s) (K:=Ideal.map C (I ι 2 s)) (fun _ ha =>
      Ideal.mem_map_of_mem C (Ideal.mem_map_of_mem MvPolynomial.C ha)) h

def morph (s : ℝ) (a N : ℕ) (V : ι → (A ι 2)[X]) :
    Jet ι 1 s a N →ₗ⁅ℚ⁆ Jet ι 2 s a N :=
  (slot s V).lift (S ι 1 s) (S ι 2 s) a N

lemma spec (V : ι → (A ι 2)[X]) (v : Jet ι 1 s a N) :
    Evaluation.Close (A:=Polynomial (A ι 2)) (ι:=ι) X N (packed ι 2 s a N (morph s a N V v))
      ((slot s V).ext.hom ∘ packed ι 1 s a N v) :=
  (slot s V).lift_spec (S ι 1 s) (S ι 2 s) v

lemma slot_cut (hs : 0 < s₀) (V : ι → (A ι 2)[X]) :
    (slot s V).ext.hom (cut ι 1 hs) = cut ι 2 hs := by
  rw [cut,Poly.Sub.ext_C]
  exact substitute_C (coefficients ι 2) (fun p : Fin 1 × ι => V p.2) _

lemma slot_raw (V : ι → (A ι 2)[X]) (i : ι) :
    (slot s V).ext.hom (raw ι (0:Fin 1) i) = V i := by
  rw [raw,Poly.Sub.ext_C]
  change (substitute (coefficients ι 2) (fun p : Fin 1 × ι => V p.2)).hom _ = _
  rw [substitute_X,multi_zero]

lemma slot_symbol (s : ℝ) (hs : 0 < s₀) (V : ι → (A ι 2)[X]) :
    (slot s V).ext.hom ∘ symbol ι hs (0:Fin 1) = (X^4 : (A ι 2)[X]) • (cut ι 2 hs • V) := by
  funext i
  simp only [Function.comp_apply,symbol,Pi.smul_apply,smul_eq_mul,RingHom.map_mul,
    RingHom.map_pow,Poly.Sub.ext_X,slot_raw,slot_cut]

def inner (ι : Type) [Fintype ι] [DecidableEq ι] (hs : 0 < s₀) (ts : Terms) :=
  Evaluation.insert (Poly.poly (D ι 2)) (X^4) (cut ι 2 hs) ts (raw ι (0:Fin 2)) (raw ι (1:Fin 2))

theorem outer (ι : Type) [Fintype ι] [DecidableEq ι] (hs : 0 < s₀) (h : s₀ < t)
    (hN : 4 < N) (b : Fin 2) :
    morph t 2 (N+1) (raw ι b) (Input.atOne ι hs h hN) = Input.atTwo ι hs h hN b := by
  apply Poly.polynomial_injective (S ι 2 t)
  have e := spec (raw ι b) (Input.atOne ι hs h hN)
  change Close _ _ _ (packed ι 2 t 2 (N+1) (Input.atTwo ι hs h hN b))
  rw [Input.atTwo,packed_symbol]
  unfold Input.atOne at e
  rw [packed_symbol,slot_symbol] at e
  exact e

theorem interior (ι : Type) [Fintype ι] [DecidableEq ι] (hs : 0 < s₀) (h : s₀ < t)
    (hN : 4 < N) (ts : Terms) :
    morph t 2 (N+1) (inner ι hs ts) (Input.atOne ι hs h hN) =
      Hopf.law ts (Input.atTwo ι hs h hN 0) (Input.atTwo ι hs h hN 1) := by
  apply Poly.polynomial_injective (S ι 2 t)
  have e := spec (inner ι hs ts) (Input.atOne ι hs h hN)
  unfold Input.atOne at e
  rw [packed_symbol,slot_symbol,inner,insert_scale ((Poly.flat _).pow 4)] at e
  have k := Poly.polynomial_law (S ι 2 t) (Input.atTwo ι hs h hN 0)
    (Input.atTwo ι hs h hN 1) ts
  change Close _ _ _ (merge _ _ _ (packed ι 2 t 2 (N+1) _) (packed ι 2 t 2 (N+1) _)) at k
  rw [Input.atTwo,Input.atTwo,packed_symbol,packed_symbol] at k
  exact fun i => (e i).trans (k i).symm

end HaefligerThurston.Evaluation.Slots
