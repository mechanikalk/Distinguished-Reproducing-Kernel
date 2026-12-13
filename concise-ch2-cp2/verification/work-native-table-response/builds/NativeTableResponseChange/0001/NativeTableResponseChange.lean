import NativeTableResponseBase

/-! Moving the site data uses only the comparisons and the transports.
Constant rows and the same edge relation suffice for both readings,
including when the pole test takes the negative branch. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Generation
variable {X : Type} {Q P : X → X → Prop} {e f o : X} {K L : X → X → X → Prop}

theorem marks_under (t : Equivalent Q P) (h : Marks Q e f o) : Marks P e f o := by
  obtain ⟨ho,pin,low,ray,edge,orbit⟩ := h
  refine ⟨(t.origin _).mp ho,fun x hx => pin x ((t.origin x).mpr hx),
    fun x => (t.radial e x).symm.trans ((low x).trans (t.same _ _ _)),?_,?_,?_⟩
  · intro a ra na x
    exact (t.radial a x).symm.trans ((ray a ((t.radial _ _).mpr ra)
      (fun hz => na ((t.origin _).mp hz)) x).trans (t.radial _ _))
  · exact fun a x ra g => (t _ _).mp (edge a x ((t.radial _ _).mpr ra) ((t _ _).mpr g))
  · intro x
    rcases orbit x with s|⟨M,z,m,u,v,s⟩
    · exact .inl ((t.same _ _ _).mp s)
    · exact .inr ⟨M,z,parallel_under t m,u,v,(t.same _ _ _).mp s⟩

theorem site_under (t : Equivalent Q P) (r : ∀ S, Transport K S → Transport L S)
    (h : Site Q e f o K) : Site P e f o L := by
  obtain ⟨m,ne,⟨M,g,s⟩,⟨S,c,u,v,fix⟩,reach⟩ := h
  refine ⟨marks_under t m,fun z => ne ((t.origin _).mpr z),
    ⟨M,⟨parallel_under t g.toParallel,fun a => (t.same _ _ _).mp (g.along a)⟩,s⟩,
    ⟨S,r S c,u,v,?_⟩,?_⟩
  · exact fun k x ck rx => fix k x
      ⟨(t.same _ _ _).mpr ck.1,(t.same _ _ _).mpr ck.2⟩ ((t.radial _ _).mpr rx)
  · intro x
    obtain ⟨T,y,d,p,ry,b⟩ := reach x
    exact ⟨T,y,r T d,p,(t.radial _ _).mp ry,b⟩

theorem site_change (t : Equivalent (KernelEdges K) (KernelEdges L))
    (r : ∀ S, Transport K S ↔ Transport L S) :
    Site (KernelEdges K) e f o K ↔ Site (KernelEdges L) e f o L :=
  ⟨site_under t (fun S => (r S).mp),site_under t.reverse (fun S => (r S).mpr)⟩

theorem pole_change (t : Equivalent (KernelEdges K) (KernelEdges L))
    (u : ∀ x z, ConstantRow K x z ↔ ConstantRow L x z) : Pole K ↔ Pole L :=
  exists_congr fun x => exists_congr fun z => and_congr (u x z) (t z z)

theorem edges_change (t : Equivalent (KernelEdges K) (KernelEdges L))
    (u : ∀ x z, ConstantRow K x z ↔ ConstantRow L x z) : Equivalent (TableEdges K) (TableEdges L) :=
  fun x y => or_congr (and_congr (pole_change t u) (t.negative x y))
    (and_congr (not_congr (pole_change t u)) (t x y))

theorem read_change (t : Equivalent (KernelEdges K) (KernelEdges L))
    (u : ∀ x z, ConstantRow K x z ↔ ConstantRow L x z) :
    Agree (ReadQ K) (ReadQ L) ∧ Agree (ReadS K) (ReadS L) := by
  have g := edges_change t u
  exact ⟨fun _ _ _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (u _ _) (exists_congr fun _ => measure_under g true),
    fun _ _ _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (u _ _) (exists_congr fun _ => measure_under g true)⟩

#print axioms marks_under
#print axioms site_under
#print axioms site_change
#print axioms pole_change
#print axioms edges_change
#print axioms read_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
