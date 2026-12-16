import NativeProfileComparison

/-! The old conclusion at the level of bundled functions. Separate
assembly of the comparison from equality of the assembled functions.
Neither of these issues arises for comparisons by relations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}


def Selects (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop)
    (a b c : Y) (u : X → Y) := ∀ x, Matches Q e f i x R a b c (u x)

def MarkedComparison (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  ∃ g : Relabel Q R, g.send e=a ∧ g.send f=b ∧ g.send i=c ∧
    ∀ d : Relabel Q R, d.send e=a → d.send f=b → d.send i=c → d.send=g.send

theorem Marked.graph {g : Relabel Q R} (mg : Marked g e f i a b c) :
    Compares Q e f i R a b c (fun x p => g.send x=p) := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,g.onto,?_⟩,mg⟩
  rintro x y _ _ rfl rfl
  exact g.respects x y

theorem Selects.agree {u v : X → Y} (s : Selects Q e f i R a b c u)
    (t : Selects Q e f i R a b c v) (h : Three Q e f i) (k : Three R a b c)
    (sy : StableEquality Y) (x : X) : u x=v x :=
  sy _ _ ((k.row_equivalence _ _).mp ((s x).unique h k (t x)))

theorem Selects.bundle {u : X → Y} (s : Selects Q e f i R a b c u)
    (h : Three Q e f i) (k : Three R a b c) (sx : StableEquality X) (sy : StableEquality Y)
    (table : SameTable Q e f i R a b c) : ∃ g : Relabel Q R, Marked g e f i a b c ∧ g.send=u := by
  have equal {x : X} {p : Y} (m : Matches Q e f i x R a b c p) : u x=p :=
    sy _ _ ((k.row_equivalence _ _).mp ((s x).unique h k m))
  obtain ⟨me,mf,mi⟩ := table.1.marks h k
  refine ⟨⟨u,?_,?_,fun x y => table.1.incident h k (s x) (s y)⟩,
    ⟨equal me,equal mf,equal mi⟩,rfl⟩
  · intro x y eq
    exact sx _ _ ((h.row_equivalence _ _).mp ((s x).symm.unique k h (eq.symm ▸ (s y).symm)))
  · intro p
    obtain ⟨x,l⟩ := table.2.point k h p
    exact ⟨x,equal l.symm⟩

theorem function_iff (h : Three Q e f i) (k : Three R a b c)
    (sx : StableEquality X) (sy : StableEquality Y) :
    MarkedComparison Q e f i R a b c ↔ SameTable Q e f i R a b c ∧
      ∃ u, Selects Q e f i R a b c u ∧ ∀ v, Selects Q e f i R a b c v → v=u := by
  constructor
  · rintro ⟨g,ge,gf,gi,one⟩
    have mg : Marked g e f i a b c := ⟨ge,gf,gi⟩
    have table := (comparison_iff h k).mp ⟨_,mg.graph⟩
    refine ⟨table,_,mg.matches h,?_⟩
    intro v sel
    obtain ⟨d,⟨de,df,di⟩,eq⟩ := sel.bundle h k sx sy table
    exact eq.symm.trans (one d de df di)
  · rintro ⟨table,u,s,one⟩
    obtain ⟨g,⟨ge,gf,gi⟩,eq⟩ := s.bundle h k sx sy table
    refine ⟨g,ge,gf,gi,?_⟩
    intro d de df di
    have md : Marked d e f i a b c := ⟨de,df,di⟩
    exact (one d.send (md.matches h)).trans eq.symm

#print axioms Selects.bundle
#print axioms function_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile
