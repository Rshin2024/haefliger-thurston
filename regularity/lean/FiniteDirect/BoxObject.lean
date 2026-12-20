import FiniteDirect.Order
import FiniteDirect.BoxData
import FiniteDirect.StripBasic

/-! Affine restriction and the unique simplex over a point. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

lemma pull_id (u : Germ R k) : pull id u = u := by
  suffices h : restrictData id (rep u) = rep u from
    (ofData_eq.mpr (show EqOn R (restrictData id (rep u)) (rep u) from by
      rw [h]; exact EqOn.refl _ _ ) : pull id u = ofData R (rep u) (valid u)).trans (ofData_rep u)
  funext a b
  simp only [restrictData,FiniteAtlasTools.endpoints,stdSimplex.map_id_apply]

lemma pull_comp (v : Fin (m+1) → Fin (k+1)) (w : Fin (j+1) → Fin (m+1))
    (u : Germ R k) : pull w (pull v u) = pull (v ∘ w) u := by
  apply ofData_eq.mpr
  have e : restrictData w (restrictData v (rep u)) = restrictData (v ∘ w) (rep u) := by
    funext a b
    simp only [restrictData,FiniteAtlasTools.endpoints,stdSimplex.map_comp_apply]
  rw [←e]
  exact (rep_pull v u).pull w

def obj (R : Region n) : Strip.Obj where
  simplex := Germ R
  pull := pull
  pull_id := pull_id
  pull_comp := pull_comp

lemma constant_valid (R : Region n) (k : ℕ) : Valid R (constant n k) := by
  refine ⟨fun a x _ => ?_, fun _ _ _ => Eventually.of_forall fun _ => rfl⟩
  exact ⟨Prod.snd,Prod.snd,⟨Set.univ,isOpen_univ,Set.mem_univ _,
    contDiff_snd.contDiffOn,contDiff_snd.contDiffOn⟩,⟨rfl,rfl⟩,
    Eventually.of_forall (fun _ => ⟨rfl,rfl⟩),Eventually.of_forall fun _ => rfl⟩

def zero (R : Region n) (k : ℕ) : Germ R k := ofData R _ (constant_valid R k)

lemma rep_zero (R : Region n) (k : ℕ) :
    EqOn R (rep (zero R k)) (constant n k) := rep_ofData _ _ _

lemma pull_zero (R : Region n) (v : Fin (m+1) → Fin (k+1)) :
    pull v (zero R k) = zero R m := pull_ofData v (constant_valid R k)

lemma zero_iff (u : Germ R k) :
    u = zero R k ↔ EqOn R (rep u) (constant n k) := by
  rw [←ofData_rep u]
  exact Iff.trans ofData_eq (by rw [ofData_rep])

lemma reduced (R : Region n) : (obj R).Reduced := by
  refine ⟨zero R 0,fun u => (zero_iff u).mpr ?_⟩
  intro a x hx
  obtain ⟨φ,ψ,h⟩ := (valid u).chart a x hx
  have hc : Continuous (fun p : Δ 0 × Δ 0 × E n => (p.1,p.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  filter_upwards [h.transport,(hc.tendsto (a,a,x)).eventually h.inverse] with z he hi
  have h0 (v : Δ 0) (i : Fin (0+1)) : v.val i = 1 := by
    have e : i = 0 := Fin.ext (by omega)
    rw [e]
    have h := v.property.2
    simpa using h
  have e : z.2.1 = z.1 := Subtype.ext (funext fun i => (h0 _ i).trans (h0 _ i).symm)
  rw [he,e]
  exact hi.2

lemma blank_pull {u : Germ R k} {r : Fin n} {t : ℝ} (h : Blank u r t)
    (v : Fin (m+1) → Fin (k+1)) : Blank (pull v u) r t := by
  intro a x hx he
  have hw := FiniteAtlasTools.here_pull v (a:=a) (h _ x hx he)
  exact ((rep_pull v u a x hx).and hw).mono fun _ e => e.1.trans e.2

end FiniteTransport.Box
