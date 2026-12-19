import FourierSlotArray
import FourierEdgeFill
import FiniteSlotAlign
/-!
# Periodicity and inverse agreement of unwrapped palettes throughout all prescribed collars
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
open ThinArray ThinArray.Slit
variable {I κ : Type} {N j : ℕ} {D : Localize.Gate ι N b}
    {w : (ι→ℤ)→κ} {a : ι→ℝ} {F : Palette ι κ (Fin (n+1))}
    {M : Localize.Markers ι N} {z : Space ι} {v : Deck ι}
    {E : Set (Graph.Ω ι)}


def seams (M : Localize.Markers ι N) : Set (Space ι × Space ι) :=
  {q | q.2∈Prefix.Phase.Lattice (Prefix.Phase.standard ι) ∧
    ∃ y∈M, project q.1∈collarAt y.1 (Graph.center N y.2) (band N/4)}

lemma margin (h : (z,v.val)∈seams M) (e : k≤b) {x : Space ι}
    (l : ‖x-z‖≤band N/4) :
    project x∈Localize.protect M (Localize.tolerance N b) k := by
  obtain ⟨_,c,w,f⟩ := h
  exact ⟨c,w,Localize.collar_mono (by linarith [Localize.margin_ge (p:=N) e] :
    band N/4+band N/4≤_) (Edge.move f l)⟩

lemma picked_eq (g : Color.Good E d A F) (s : d*A 1≤1/4) (m : project z∈E)
    (t : Point n) (i j : κ) :
    action (Sheet.localLift (plots F i) t) z=action (Sheet.localLift (plots F j) t) z := by
  obtain ⟨p,h⟩ := Sheet.canonical (g.small i) s
  obtain ⟨q,e⟩ := Sheet.canonical (g.small j) s
  apply Sheet.lift_eq (Sheet.close ((p.slice _ 1).trans s)) (Sheet.close ((q.slice _ 1).trans s))
  rw [h,e]
  exact (g.same _ _).norm _ m _

variable {U : Wrapped a w d B F}

lemma near (g : Color.Good E d A F) (s : d*A 1≤1/4) (t : Point n) (z : Space ι) :
    ‖U.perm t z-z‖≤d*A 1 := by
  rw [U.spec,Sheet.paste,Sheet.stitch]
  exact Sheet.close ((Sheet.canonical (g.small _) s).1.slice _ 1) z

lemma periodic (g : Color.Good E d A F) (s : d*A 1≤1/4) (m : project z∈E)
    (t : Point n) (v : Deck ι) : U.perm t (z+v.val)=U.perm t z+v.val := by
  rw [U.spec,Sheet.paste,Sheet.stitch,Sheet.stitch,add_comm z,action_deck]
  exact (congrArg (v.val+·) (picked_eq g s m _ _ _)).trans (add_comm ..)

lemma inverse_periodic (g : Color.Good (Localize.protect M (Localize.tolerance N b) k) d A F)
    (s : d*A 1≤band N/8) (e : k≤b) (h : (z,v.val)∈seams M)
    (t : Point n) {p : Space ι} (l : ‖p-z‖≤band N/8) :
    (U.perm t).symm (p+v.val)=(U.perm t).symm p+v.val := by
  have r : d*A 1≤1/4 := by linarith [(spaced N).small]
  have h₁ := near (U:=U) g r t ((U.perm t).symm p)
  rw [Equiv.apply_symm_apply,norm_sub_rev] at h₁
  have q := margin h e (show ‖(U.perm t).symm p-z‖≤band N/4 from
    (norm_sub_le_norm_sub_add_norm_sub _ p _).trans (by linarith))
  exact (U.perm t).symm_apply_eq.mpr (by rw [periodic g r q,Equiv.apply_symm_apply])

theorem align (g : Color.Good (Localize.protect M (Localize.tolerance N b) k) d A F)
    (s : d*A 1≤band N/8) (e : k≤b) (h : (z,v.val)∈seams M) :
    FiniteSlot.Align U.perm U.perm z (z+v.val) := by
  intro t
  refine ⟨(Equiv.addRight v.val).symm,?_⟩
  have ht : ∀ᶠ x : Point n × Space ι in 𝓝 (t,0), ‖x.2‖<band N/8 :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
      (by simpa using (show 0<band N/8 from div_pos (spaced N).pos (by norm_num))))
  filter_upwards [ht] with x hx
  rw [add_right_comm z, inverse_periodic g s e h _ (by simpa using hx.le)]
  exact ((Equiv.addRight v.val).symm_apply_apply _).symm


end HaefligerThurston.Fourier.Slot
