import FourierMotion
import WallLinear
/-!
# Concrete Fourier clusters for the two changes of tuple algebra

At each level, admissibility of a set means admissibility of all
ordered pairs, including the diagonal. The product and both graph
prisms advance the level by exactly one.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Wall.Tuples

section allPairs
variable {A B : Type} [Monoid A] [Monoid B]

def allPairs (P : ℕ → A → A → Prop) (k : ℕ) (S : Set A) :=
  ∀ a ∈ S, ∀ b ∈ S, P k a b

def pairCluster (P : ℕ → A → A → Prop)
    (one : ∀ k, P k 1 1)
    (weak : ∀ {k r a b}, k ≤ r → P k a b → P r a b)
    (mul : ∀ {k a b c d}, P k a b → P k c d → P (k+1) (a*c) (b*d)) : Cluster A where
  good := allPairs P
  unit k := ⟨{1},by
    intro a ha b hb;rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb];exact one k,
    Set.mem_singleton _⟩
  weaken e h a ha b hb := weak e (h a ha b hb)
  mult {k S T} h g := by
    refine ⟨{z | ∃ a ∈ S, ∃ b ∈ T, a*b=z},?_,fun a ha b hb => ⟨a,ha,b,hb,rfl⟩⟩
    rintro _ ⟨a,ha,c,hc,rfl⟩ _ ⟨b,hb,d,hd,rfl⟩
    exact mul (h a ha b hb) (g c hc d hd)

omit [Monoid A] [Monoid B] in
lemma send {P : ℕ → A → A → Prop} {Q : ℕ → B → B → Prop} (f : A → B)
    (h : ∀ {k a b}, P k a b → Q (k+1) (f a) (f b)) (k : ℕ) (S : Set A)
    (u : allPairs P k S) :
    ∃ T, allPairs Q (k+1) T ∧ ∀ a ∈ S, f a ∈ T := by
  refine ⟨f '' S,?_,fun a ha => ⟨a,ha,rfl⟩⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact h (u a ha b hb)

end allPairs

namespace Schedule
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    {x y : F ι H n} {g h : G} {a b : F ι H n × G}

def formal : Cluster (F ι H n) :=
  pairCluster s.Formal s.formal_one (fun e h => s.formal_mono e h) (fun u v => s.formal_mul u v)

def mixed : Cluster (F ι H n × G) :=
  pairCluster (s.Mixed π) (s.mixed_one π) (fun e h => s.mixed_mono π e h)
    (fun u v => s.mixed_mul π u v)

def actual : Cluster G :=
  pairCluster (s.ActualPair π) (s.actual_one π) (fun e h => s.actual_mono π e h)
    (fun u v => s.actual_mul π u v)

lemma flow_pair (u : s.Formal k x y) : s.Mixed π (k+1) (s.viaFlow π x) (s.viaFlow π y) := by
  have h := s.formal_mono (Nat.le_succ _) u
  exact ⟨h,s.attached_flow π u.left (fun e => (h.pair e).left),
    s.attached_flow π u.right (fun e => (h.pair e).right)⟩

lemma log_pair (u : s.ActualPair π k g h) : s.Mixed π (k+1) (s.viaLog π g) (s.viaLog π h) := by
  obtain ⟨x,y,p⟩ := u
  exact s.replaced π p (s.log_move π p.left) (s.log_move π p.right)

lemma left_project (u : s.Mixed π k a b) : s.Formal (k+1) a.1 b.1 :=
  s.formal_mono (Nat.le_succ _) u.formal

lemma right_project (u : s.Mixed π k a b) : s.ActualPair π (k+1) a.2 b.2 :=
  ⟨a.1,b.1,s.mixed_mono π (Nat.le_succ _) u⟩

lemma prism (f : F ι H n × G → F ι H n × G)
    (v : ∀ a, supported s.sym a.1 → s.Attached π k a → s.Move π k a (f a))
    (S : Set (F ι H n × G)) (u : (s.mixed π).good k S) :
    ∃ T, (s.mixed π).good (k+1) T ∧ ∀ a ∈ S, f a ∈ T ∧ a ∈ T := by
  refine ⟨{b | ∃ a ∈ S, s.Move π k a b},?_,?_⟩
  · rintro _ ⟨a,ha,hm⟩ _ ⟨b,hb,hn⟩
    exact s.replaced π (u a ha b hb) hm hn
  · intro a ha
    have e := u a ha a ha
    exact ⟨⟨a,ha,v _ e.formal.left e.left⟩,⟨a,ha,s.stay π e.formal.left e.left⟩⟩

theorem flow_graph :
    (s.mixed π).Graph s.formal (MonoidHom.fst _ _) (s.viaFlow π) where
  proj := send (P:=s.Mixed π) (Q:=s.Formal) Prod.fst (fun u => s.left_project π u)
  lift := send (P:=s.Formal) (Q:=s.Mixed π) (s.viaFlow π) (fun h => s.flow_pair π h)
  mix _ := s.prism π (fun a => s.viaFlow π a.1) (fun _ hs p => s.flow_move π hs p)

theorem log_graph :
    (s.mixed π).Graph (s.actual π) (MonoidHom.snd _ _) (s.viaLog π) where
  proj := send (P:=s.Mixed π) (Q:=s.ActualPair π) Prod.snd (fun u => s.right_project π u)
  lift := send (P:=s.ActualPair π) (Q:=s.Mixed π) (s.viaLog π) (fun h => s.log_pair π h)
  mix _ := s.prism π (fun a => s.viaLog π a.2) (fun _ _ p => s.log_move π p)

end Schedule
end HaefligerThurston.Fourier
