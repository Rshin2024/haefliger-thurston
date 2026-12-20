import FiniteDirect.RecoveryReadLocal

/-!
# Reading a recovered sheet as a single simplex with prescribed faces

Glue the local germ formulas on the image of x ↦ (x,x,0). The ambient
representative can take arbitrary values elsewhere. At each face both
motions preserve one fixed view. They agree by its local left inverse.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable {n m k : ℕ} {u : Fin (k+2) → Cell n k}
    {d : FramedCover n m (Disk k)} {b : Buffer d} {D : Registry b}
    {x : Disk k} {T : Motion n k}

/-- Only the center along the diagonal is prescribed. -/
def motionData (T : Motion n k) : Data n (k+1) := fun a b z => T (a,b,z)

theorem rep_tends (v : Cell n k) (a : Δ k) :
    Tendsto (fun p : Δ k × Δ k × Model n => rep v p.1 p.2.1 p.2.2)
      (𝓝 (a,a,0)) (𝓝 0) := by
  obtain ⟨φ,ψ,h⟩ := (valid v).chart a 0 (Set.mem_singleton _)
  have hs : Tendsto (fun p : Δ k × Δ k × Model n => p.1) (𝓝 (a,a,0)) (𝓝 a) :=
    continuous_fst.tendsto _
  have ht : Tendsto (fun p : Δ k × Δ k × Model n => p.2.1) (𝓝 (a,a,0)) (𝓝 a) :=
    continuous_snd.fst.tendsto _
  have hz : Tendsto (fun p : Δ k × Δ k × Model n => p.2.2) (𝓝 (a,a,0)) (𝓝 0) :=
    continuous_snd.snd.tendsto _
  exact (h.tendsto_psi ht (h.tendsto_phi hs hz)).congr' (EventuallyEq.symm h.transport)

namespace Sheet
variable (S : Recovery.Sheet u D)

theorem glue :
    ∃ T : Motion n k, ∀ x : Disk k, S.LocalMotion x T := by
  let diag : Disk k → Inputs n k := fun x => (x,x,0)
  let K := Set.range diag
  have hc : IsCompact K := isCompact_range (show Continuous diag from
    continuous_id.prodMk (continuous_id.prodMk continuous_const))
  let q : ↥K → Disk k := fun p => p.val.1
  have hq : Continuous q := continuous_subtype_val.fst
  have hd (p : ↥K) : diag (q p) = p.val := by
    obtain ⟨y,hy⟩ := p.property
    change diag p.val.1 = p.val
    rw [←hy]
  choose maps hm using fun p : ↥K => S.local_formula (q p)
  have hu (p : ↥K) : S.LocalMotion (q p) (maps p) := (hm p).self_of_nhds
  have he (p : ↥K) : ∀ᶠ a in 𝓝 p, maps p =ᶠ[𝓝 a.val] maps a := by
    filter_upwards [(hq.tendsto p).eventually (hm p)] with a ha
    rw [← hd a]
    exact S.unique ha (hu a)
  obtain ⟨T,hT⟩ := Plaque.glue_on hc maps he
  refine ⟨T,fun x => ?_⟩
  let p : ↥K := ⟨diag x,x,rfl⟩
  exact (hu p).congr (hT p).symm

variable {S} in
theorem disk_valid (hT : ∀ x, S.LocalMotion x T) :
    Box.Valid (center n) (motionData T) := by
  refine ⟨?_,fun _ _ h => False.elim h⟩
  intro x z hz
  have he : z = 0 := Set.mem_singleton_iff.mp hz
  subst z
  obtain ⟨i,hi⟩ := active_index b x
  exact chart_of_reading (S.view_smooth x i) (S.view_unit hi)
    (hT x).tends ((hT x).reads i hi)

/-- Equality is on a full neighborhood of (a,a,0) with both face parameters
free. In particular this identifies the simplicial restriction of the germ. -/
theorem face_here (hT : ∀ x, S.LocalMotion x T) (i : Fin (k+2)) (a : Δ k) :
    Plaque.Here (restrictData i.succAbove (motionData T)) (rep (u i)) a 0 := by
  let x := (facePoint i a).val
  obtain ⟨j,hj⟩ := active_index b x
  obtain ⟨g,hg⟩ := S.view_pair hj
  let L : Δ k × Δ k × Model n → Inputs n k := fun p =>
    (stdSimplex.map i.succAbove p.1,stdSimplex.map i.succAbove p.2.1,p.2.2)
  have hL : Continuous L :=
    ((stdSimplex.continuous_map _).comp continuous_fst).prodMk
      (((stdSimplex.continuous_map _).comp continuous_snd.fst).prodMk continuous_snd.snd)
  have he : Tendsto L (𝓝 (a,a,0)) (𝓝 (x,x,0)) := hL.tendsto _
  have h₀ := he.eventually (S.forced hj hg (hT x))
  have h₁ := forced_along hg ((end_tends x).comp he) (rep_tends (u i) a)
    (q:=fun p => S.view x j ((L p).1.val,(L p).2.2))
    (S.reads j (facePoint i a) hj i a rfl)
  filter_upwards [h₀,h₁] with p hp hq
  exact hp.trans hq.symm

theorem face_eq (hT : ∀ x, S.LocalMotion x T) (i : Fin (k+2)) :
    Box.pull i.succAbove (ofData (center n) (motionData T) (disk_valid hT)) = u i := by
  rw [pull_ofData]
  refine Eq.trans ?_ (ofData_rep (u i))
  apply ofData_eq.mpr
  intro a z hz
  have he : z = 0 := Set.mem_singleton_iff.mp hz
  subst z
  exact S.face_here hT i a

end Sheet

theorem read_sheet (S : Recovery.Sheet u D) :
    ∃ v : Cell n (k+1), ∀ i : Fin (k+2), Box.pull i.succAbove v = u i := by
  obtain ⟨T,hT⟩ := S.glue
  exact ⟨ofData (center n) (motionData T) (Sheet.disk_valid hT), S.face_eq hT⟩

end FiniteDirect.Recovery
