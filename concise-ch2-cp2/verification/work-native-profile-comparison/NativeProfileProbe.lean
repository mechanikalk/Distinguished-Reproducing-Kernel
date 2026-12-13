import NativeLookupSolution

/-! Each question about a radial point uses only a pair of finite drawings.
One family tests the point itself, another tests its axial polar. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

def Window (Q : X → X → Prop) (e f i x : X) (t s : GaussianTerm) :=
  ∃ u, t.Draw Q e f i u ∧ (u=x ∨
    ∃ d a w b r, Difference Q e f u x d ∧ NormGraph Q e f d a ∧
      NormGraph Q e f w b ∧ Plus Q e f a b r ∧ s.Draw Q e f i r)

def PolarWindow (Q : X → X → Prop) (e f i x : X) (t s : GaussianTerm) :=
  ∃ y, Radial Q e y ∧ Q x y ∧ Window Q e f i y t s

def SameTests (Q : X → X → Prop) (e f i x : X) (R : Y → Y → Prop) (a b c p : Y) :=
  (Origin Q x ↔ Origin R p) ∧
  (∀ t s, Window Q e f i x t s ↔ Window R a b c p t s) ∧
  (∀ t s, PolarWindow Q e f i x t s ↔ PolarWindow R a b c p t s)

theorem SameTests.refl (Q : X → X → Prop) (e f i x : X) : SameTests Q e f i x Q e f i x :=
  ⟨Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem SameTests.symm (g : SameTests Q e f i x R a b c p) : SameTests R a b c p Q e f i x :=
  ⟨g.1.symm,fun t s => (g.2.1 t s).symm,fun t s => (g.2.2 t s).symm⟩

theorem SameTests.trans {r : Z} (g : SameTests Q e f i x R a b c p)
    (d : SameTests R a b c p S j k m r) : SameTests Q e f i x S j k m r :=
  ⟨g.1.trans d.1,fun t s => (g.2.1 t s).trans (d.2.1 t s),
    fun t s => (g.2.2 t s).trans (d.2.2 t s)⟩

theorem polar_single (h : Three Q e f i) (rx : Radial Q e x)
    (ry : Radial Q e y) (rz : Radial Q e z) (xy : Q x y) (xz : Q x z) : y=z := by
  obtain ⟨_,moves,mirror,project,_⟩ := h.ground
  have rays := moves.full_rays mirror project
  have nz : ¬ Origin Q x := fun ho => ho y xy
  obtain ⟨g,_,_,_,test⟩ := mirror
  obtain ⟨u,mu,o,ho,pu⟩ := (test y x ry rx).mp xy
  obtain ⟨v,mv,w,hw,pv⟩ := (test z x rz rx).mp xz
  have eq := moves.cancel ho pu (moves.zero_unique hw ho ▸ pv)
  exact g.inj (cancel_factor rays nz (eq ▸ mu) mv)

theorem polar_window_iff (h : Three Q e f i) (rx : Radial Q e x) (ry : Radial Q e y)
    (xy : Q x y) : PolarWindow Q e f i x t s ↔ Window Q e f i y t s := by
  constructor
  · rintro ⟨z,rz,xz,test⟩
    exact polar_single h rx rz ry xz xy ▸ test
  · exact fun test => ⟨y,ry,xy,test⟩

/-- Zero is a rapid constant using only a drawing of zero and self-comparison. -/
theorem zero_rapid (h : Three Q e f i) (ho : Origin Q o) :
    PointRapid Q e f i (fun _ => o) := by
  obtain ⟨_,moves,mirror,_,_⟩ := h.ground
  have tr := moves.times_one mirror (zero_axis ho)
  have one := moves.commute ho (moves.plus_zero (.inl rfl) ho)
  have hz : IntegerTerm.Equal Q e f (.mul (.lit 0) .one)
      (.mul (.nat 0) (.add (.nat 0) .one)) :=
    ⟨o,⟨o,ho,e,rfl,tr⟩,o,ho,e,⟨o,ho,e,rfl,one⟩,tr⟩
  exact ⟨fun _ => ⟨0,0,0⟩,fun _ => ⟨.zero,⟨hz,hz⟩,ho⟩,fun n _ _ _ _ => h.self_near _ n⟩

#print axioms polar_single
#print axioms polar_window_iff
#print axioms zero_rapid
end Concise.NativeIncidenceDiagram.LocalBook.Profile
