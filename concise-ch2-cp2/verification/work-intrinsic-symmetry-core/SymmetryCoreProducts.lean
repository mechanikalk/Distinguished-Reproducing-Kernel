import SymmetryCoreAxis


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

theorem sc_double (m : sc_pair Q M N) : sc_pair Q (Chain M M) (Chain N N) := by
  have join {T} (h : LineMotion Q T) : LineMotion Q (Chain T T) := by
    refine ⟨?_,?_,fun ⟨_,r,s⟩ k => (h.2.2 r k).trans (h.2.2 s k)⟩
    · intro x
      obtain ⟨a,r⟩ := h.1 x
      obtain ⟨b,s⟩ := h.1 a
      exact ⟨_,a,r,s⟩
    intro x
    obtain ⟨a,r⟩ := h.2.1 x
    obtain ⟨b,s⟩ := h.2.1 a
    exact ⟨_,a,s,r⟩
  exact ⟨join m.1,join m.2.1,fun ⟨_,l,r⟩ ⟨_,a,b⟩ => (m.2.2 l a).trans (m.2.2 r b)⟩

theorem sc_product (p : Spine Q e f o) (m : sc_pair Q M N) (ea : M e a)
    (rx : Radial Q e x) (xu : M x u) : Times Q e f a x u :=
  p.parallel_product (sc_parallel p m) (sc_fixed p m) ea rx xu

/-- Read back a scalar square without presupposing a square root. -/
theorem sc_squares (p : Spine Q e f o) (rep : sc_repeat Q e o) (a : X)
    (ra : Radial Q e a) : ∃ t, Times Q e f t t a := by
  rcases sc_target rep ra with eq|⟨⟨M,N,z,m,ez,za⟩,_⟩
  · subst a
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  exact ⟨_,sc_product p m ez ((p.aligned_axis z).mp (m.1.aligned ez)) za⟩

/-- Compare the identity frame and the frame reaching b.
    Reproducing the same target in both orders forces ab = ba. -/
theorem sc_abelian (p : Spine Q e f o) (rep : sc_repeat Q e o) : Abelian Q e f := by
  intro a b d ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases rep a ra with eq|⟨M,N,m,all⟩
  · subst a
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  rcases sc_target rep rb with eq|⟨⟨U,V,t,n,et,tb⟩,_⟩
  · subst b
    obtain rfl := p.incidence.rays.single ab (p.times_zero_right ra)
    exact p.times_zero_left ra
  obtain ⟨z,ez⟩ := m.1.1 e
  obtain ⟨k,zk⟩ := m.1.1 z
  have ak : a=k := (all _ _ (sc_refl Q) k).mpr ⟨e,z,k,rfl,ez,zk,fun _ => Iff.rfl⟩
  subst k
  obtain ⟨c,bc⟩ := m.1.1 b
  obtain ⟨w,cw⟩ := m.1.1 c
  have aw := (all _ _ (sc_double n) w).mpr ⟨b,c,w,⟨t,et,tb⟩,bc,cw,fun _ => Iff.rfl⟩
  have dw := p.incidence.rays.single ab (sc_product p (sc_double m) ⟨z,ez,zk⟩ rb ⟨c,bc,cw⟩)
  exact dw.symm ▸ sc_product p (sc_double n) ⟨t,et,tb⟩ ra aw

theorem sc_repeat_of (st : Start Q e f o) (rep : rl_round Q e o) : sc_repeat Q e o := by
  have p := (start_iff.mp st).realizes.spine
  have center := (central_iff p).mpr ((commute_abelian p).mp st.2.1)
  intro a ra
  rcases rep a ra with eq|⟨z,all⟩
  · exact .inl eq
  obtain ⟨M,N,m,ez,za⟩ := (all a).mpr rfl
  have dbl := sc_double (sc_basic m)
  refine .inr ⟨M,N,sc_basic m,?_⟩
  intro U V g b
  have unique {t u v w} (et : U e t) (tu : M t u) (uv : M u v) (aw : U a w) : v=w :=
    center _ _ (sc_parallel p dbl) (sc_parallel p g) (sc_fixed p dbl) (sc_fixed p g)
      a t v w ⟨z,ez,za⟩ et ⟨u,tu,uv⟩ aw
  constructor
  · intro ab
    obtain ⟨t,et⟩ := g.1.1 e
    obtain ⟨u,tu⟩ := m.1.1 t
    obtain ⟨v,uv⟩ := m.1.1 u
    exact ⟨_,_,_,et,tu,uv,by rw [unique et tu uv ab]; exact fun _ => Iff.rfl⟩
  rintro ⟨t,u,v,et,tu,uv,row⟩
  obtain ⟨w,aw⟩ := g.1.1 a
  have rw' := p.parallel_axis (sc_parallel p g) (sc_fixed p g) ra aw
  have row' : SameRow Q w b := unique et tu uv aw ▸ row
  exact (p.axis rw' (fun j => (row' j).symm)).symm ▸ aw

#print axioms sc_double
#print axioms sc_product
#print axioms sc_squares
#print axioms sc_abelian
#print axioms sc_repeat_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
