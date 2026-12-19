import FourierWords
/-!
# Both graph prisms preserve the bound on actual expression lengths
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Wall.Tuples

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G) (raw : Set G)

lemma word_prism (f : F ι H n × G → F ι H n × G)
    (S : Set (F ι H n × G)) (u : (s.mixedWords π raw).good k S)
    (v : ∀ a ∈ S, s.Move π k a (f a))
    (w : ∀ a ∈ S, s.Recorded π raw (k+1) (f a).2) :
    ∃ T, (s.mixedWords π raw).good (k+1) T ∧ ∀ a ∈ S, f a ∈ T ∧ a ∈ T := by
  let T := {b | ∃ a ∈ S, s.Move π k a b ∧ s.Recorded π raw (k+1) b.2}
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨a,ha,hm,_⟩ _ ⟨b,hb,hn,_⟩
    exact s.replaced π (u.1 a ha b hb) hm hn
  · rintro _ ⟨_,_,_,h⟩
    exact h
  · intro a ha
    have e := u.1 a ha a ha
    exact ⟨⟨a,ha,v a ha,w a ha⟩,⟨a,ha,s.stay π e.formal.left e.left,
      s.recorded_mono π raw (Nat.le_succ k) (u.2 a ha)⟩⟩

theorem flow_word_graph :
    (s.mixedWords π raw).Graph s.formal (MonoidHom.fst _ _) (s.viaFlow π) where
  proj k S h := (s.flow_graph π).proj k S h.1
  lift k S h := by
    refine ⟨s.viaFlow π '' S,⟨?_,?_⟩,fun a ha => ⟨a,ha,rfl⟩⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact s.flow_pair π (h a ha b hb)
    · rintro _ ⟨a,ha,rfl⟩
      exact s.recorded_flow π raw (s.formal_mono (Nat.le_succ k) (h a ha a ha))
  mix k S h := by
    apply s.word_prism π raw (fun a => s.viaFlow π a.1) S h
    · intro a ha
      have e := h.1 a ha a ha
      exact s.flow_move π e.formal.left e.left
    · intro a ha
      exact s.recorded_flow π raw (s.formal_mono (Nat.le_succ k) (h.1 a ha a ha).formal)

theorem log_word_graph :
    (s.mixedWords π raw).Graph (s.actualWords π raw) (MonoidHom.snd _ _) (s.viaLog π) where
  proj k S h := by
    refine ⟨Prod.snd '' S,⟨?_,?_⟩,fun a ha => ⟨a,ha,rfl⟩⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact s.right_project π (h.1 a ha b hb)
    · rintro _ ⟨a,ha,rfl⟩
      exact s.recorded_mono π raw (Nat.le_succ k) (h.2 a ha)
  lift k S h := by
    refine ⟨s.viaLog π '' S,⟨?_,?_⟩,fun a ha => ⟨a,ha,rfl⟩⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact s.log_pair π (h.1 a ha b hb)
    · rintro _ ⟨a,ha,rfl⟩
      exact s.recorded_mono π raw (Nat.le_succ k) (h.2 a ha)
  mix k S h := s.word_prism π raw (fun a => s.viaLog π a.2) S h
    (fun a ha => s.log_move π (h.1 a ha a ha).left)
    (fun a ha => s.recorded_mono π raw (Nat.le_succ k) (h.2 a ha))

end HaefligerThurston.Fourier.Schedule
