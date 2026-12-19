import PathsEndsActual
import AssemblyTrace

/-! Scalar balance at the height-one sources. -/
noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)
open Finsupp (single)

lemma height_zero {d : B.Station} (h : B.height d=0) : B.flags d=[] :=
  ((Run.member_eligible d.2.property).point_shape h).choose_spec.choose_spec.2

lemma edge_zero {e : B.Event} (h : B.height (B.src e)=1) :
    B.height (B.dst e)=0 ∧ B.gain e=0 ∧ B.flags (B.dst e)=[] := by
  have g := B.gain_eq e
  exact ⟨by omega,by omega,B.height_zero (by omega)⟩

theorem signed_pair {d : B.Station} (h : B.height d=1) :
    ∃ p n, B.row d = single p 1 - if B.flags d=[] then single n 1 else 0 :=
  (Run.member_eligible d.2.property).signed_pair h

lemma edge_sign (e : B.Event) (h : B.height (B.src e)=1) :
    B.amount e=1 ∨ B.amount e= -1 := by
  change B.height e.1=1 at h
  have b := B.amount_nonzero e
  obtain ⟨p,n,c⟩ := B.signed_pair h
  change B.row e.1 e.2.val≠0 at b
  change B.row e.1 e.2.val=1 ∨ B.row e.1 e.2.val= -1
  generalize e.2.val=z at b ⊢
  rw [c,Finsupp.sub_apply,Finsupp.single_apply] at b ⊢
  by_cases u : B.flags e.1=[]
  · rw [ite_eq_left u,Finsupp.single_apply] at b ⊢
    split_ifs at * <;> omega
  rw [ite_eq_right u,Finsupp.zero_apply] at b ⊢
  split_ifs at * <;> omega

lemma amount_sum {d : B.Station} (h : B.height d=1) (v : B.flags d=[]) :
    ∑ p ∈ (B.row d).support.attach, B.amount ⟨d,p⟩ = 0 := by
  let T := @Finsupp.liftAddHom ((B.run d.1).Key × Manual.Symbol ι) ℤ ℤ _ _
    (fun _ => AddMonoidHom.id _)
  obtain ⟨p,n,c⟩ := B.signed_pair h
  rw [ite_eq_left v] at c
  have e : T (B.row d)=0 := by
    rw [c,map_sub]
    unfold T
    rw [Finsupp.liftAddHom_apply_single,Finsupp.liftAddHom_apply_single,sub_self]
  rw [each_sum] at e
  simp only [T,Finsupp.liftAddHom_apply_single,AddMonoidHom.id_apply] at e
  exact (Finset.sum_attach (B.row d).support (B.row d)).trans e

lemma color_fiber (d : B.Station) (j : Color ι Q.d m) :
    (∑ p ∈ (B.row d).support.attach.filter (fun p => B.color ⟨d,p⟩=j),
      B.amount ⟨d,p⟩) =
      if d ∈ Set.range (B.fromLane j) then signed j else 0 := by
  split
  · rename_i h
    obtain ⟨⟨⟨s,q⟩,c⟩,e⟩ := h
    change s=d at e
    subst s
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,c⟩)]
    · exact B.signed_lane j ⟨⟨d,q⟩,c⟩
    intro p hp ne
    have k : B.color ⟨d,p⟩=j := (Finset.mem_filter.mp hp).2
    have v := B.fromLane_inj j (a₁:=⟨⟨d,p⟩,k⟩) (a₂:=⟨⟨d,q⟩,c⟩) rfl
    exact False.elim (ne (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val v)).2))
  rename_i h
  apply Finset.sum_eq_zero
  intro p hp
  exact False.elim (h ⟨⟨⟨d,p⟩,(Finset.mem_filter.mp hp).2⟩,rfl⟩)

theorem color_sum [Fintype (Color ι Q.d m)] {d : B.Station} (h : B.height d=1) (v : B.flags d=[]) :
    (∑ j, if d ∈ Set.range (B.fromLane j) then signed j else 0) = 0 := by
  simp_rw [←B.color_fiber d]
  exact (Finset.sum_fiberwise (B.row d).support.attach (fun p => B.color ⟨d,p⟩)
    (fun p => B.amount ⟨d,p⟩)).trans (B.amount_sum h v)

end HaefligerThurston.Paths.Batch
