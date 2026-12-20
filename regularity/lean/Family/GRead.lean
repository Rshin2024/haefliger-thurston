import Family.GControl
import Family.GBounds
import Family.GSymbol
import Family.GAffine

/-! # Every finite plot filling supplies an actual discrete bar certificate -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools.Strip
variable {d : ℕ}

/-- The two endpoints and their inverses are compactly supported and C^(d+1). -/
theorem ratio_ctrl {k : ℕ} (p : P d k) (i j : Fin (k+1)) :
    ∃ C : ℝ, ctrl C (ratio p i j) := by
  obtain ⟨R,hR⟩ := p.regular.support
  apply has_ctrl
  · exact ⟨R,(hR (vert i)).mul (hR (vert j)).inv⟩
  · exact (p.regular.jets.regular (vert i)).comp (p.regular.back (vert j))
  · exact (p.regular.jets.regular (vert j)).comp (p.regular.back (vert i))

theorem affine_read {f g : D d} {t : J d 2} (h : Affine (tri f g) t) :
    read (forget t) = M.edge f g := by
  rw [read, h.ratio_eq, h.ratio_eq]
  change M.edge ((f*g)*g⁻¹) (g * (1:D d)⁻¹) = _
  rw [mul_inv_cancel_right, inv_one, mul_one]

theorem read_torus {f g : D d} {t u : J d 2}
    (ht : Affine (tri f g) t) (hu : Affine (tri g f) u) :
    readLin d ((toPlots d).push 2 ((joint d).gen t - (joint d).gen u)) = M.torus f g := by
  rw [map_sub]
  erw [(toPlots d).push_gen (k := 2) t, (toPlots d).push_gen (k := 2) u]
  rw [map_sub]
  exact congrArg₂ (· - ·) ((read_gen (forget t)).trans (affine_read ht))
    ((read_gen (forget u)).trans (affine_read hu))

theorem read_sum (w : (plots d).Ch 3) :
    readLin d ((plots d).d 2 w) =
      ∑ i ∈ w.support, w i • M.bd (ratio i 0 1) (ratio i 1 2) (ratio i 2 3) := by
  conv_lhs => rw [Obj.expand w, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul, map_zsmul]
    exact congrArg (fun x => w i • x) (read_boundary i)

theorem read_bounds {f g : D d} (w : (plots d).Ch 3)
    (e : readLin d ((plots d).d 2 w) = M.torus f g) : M.Bounds f g :=
  finite_bounds (α := P d 3) (fun p => ratio p 0 1) (fun p => ratio p 1 2)
    (fun p => ratio p 2 3) (fun p => ⟨ratio_ctrl p _ _,ratio_ctrl p _ _,ratio_ctrl p _ _⟩)
    w (e.symm.trans (read_sum w))

theorem read_torsion {f g : D d} (w : (plots d).Ch 3) {m : ℕ} (hm : 0 < m)
    (e : readLin d ((plots d).d 2 w) = (m:ℤ) • M.torus f g) : M.Torsion f g :=
  finite_torsion (α := P d 3) (fun p => ratio p 0 1) (fun p => ratio p 1 2)
    (fun p => ratio p 2 3) (fun p => ⟨ratio_ctrl p _ _,ratio_ctrl p _ _,ratio_ctrl p _ _⟩)
    w hm (e.symm.trans (read_sum w))

end HTFamily.G
