import NativeTableResponseBase

/-! Every radial target of a nonzero point occurs under a dilation.
At the origin the radial relation includes every point, so silence there
requires the first point to be the origin too. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f o x y r t : X}

theorem silent_bridge (m : Bridge Q Q S) (u : S x r) (v : S y t)
    (h : Silent Q x y) : Silent Q r t := by
  intro w rw hit
  obtain ⟨_,d,_,g⟩ := m.flip.ray v rw
  exact h _ g ((m.edge u d).mpr hit)

theorem silent_pair (p : Spine Q e f o) (h : Silent Q x y) :
    Projective.pairing Q e x y o := by
  refine ⟨zero_axis p.origin,?_⟩
  rintro s v ⟨_,_,_,d,_,yw,row⟩
  exact ⟨fun hit => (p.origin s hit).elim,fun hit =>
    (h _ (d.ray yw) (p.symmetric ((row x).mpr (p.symmetric hit)))).elim⟩

theorem radial_scale (p : Spine Q e f o) (ny : ¬ Origin Q y) (rt : Radial Q y t) :
    ∃ s, ProjectiveScale Q e s y t := by
  obtain ⟨S,a,m,ya,ra⟩ := p.orbits.transitive y
  have na : ¬ Origin Q a := fun h => ny ((m.origin ya).mpr h)
  obtain ⟨b,tb,_,ab⟩ := m.ray ya rt
  obtain ⟨z,rz,za,_⟩ := p.divide_right ra na ((p.pencil ra na _).mp ab)
  obtain ⟨D,d,de⟩ := p.moves.dilations z rz
  obtain ⟨_,da⟩ := d.total a
  have dab : D a b := p.incidence.rays.single (p.incidence.product p.moves d de ra da) za ▸ da
  let T := fun u v => Radial Q u v ∧ ∃ i j, S u i ∧ D i j ∧ S v j
  have lift : Dilation Q T := by
    refine ⟨?_,fun h => h.1,?_⟩
    · intro u
      obtain ⟨i,ui⟩ := m.left u
      obtain ⟨_,ij⟩ := d.total i
      obtain ⟨_,vj,_,uv⟩ := m.flip.ray ui (d.ray ij)
      exact ⟨_,uv,_,_,ui,ij,vj⟩
    · rintro k u v w z nk same ⟨_,_,_,ui,ij,wj⟩ ⟨_,_,_,vl,ln,zn⟩
      obtain ⟨_,kg⟩ := m.left k
      exact m.flip.same kg wj zn (d.compatible (fun g => nk ((m.origin kg).mpr g))
        (m.same kg ui vl same) ij ln)
  obtain ⟨_,es⟩ := lift.total e
  exact ⟨_,lift.ray es,T,t,lift,es,⟨rt,a,b,ya,dab,tb⟩,fun _ => Iff.rfl⟩

theorem silent_iff (p : Spine Q e f o) (ny : ¬ Origin Q y) :
    Silent Q x y ↔ Projective.pairing Q e x y o := by
  refine ⟨silent_pair p,?_⟩
  intro g t rt hit
  obtain ⟨s,d⟩ := radial_scale p ny rt
  exact p.origin s ((g.2 s t d).mpr hit)

theorem silent_origin (hy : Origin Q y) : Silent Q x y ↔ Origin Q x :=
  ⟨fun h t => h t (swap_radial (zero_axis hy)),fun h t _ => h t⟩

theorem silent_exact (p : Spine Q e f o) :
    Silent Q x y ↔ Projective.pairing Q e x y o ∧ (Origin Q y → Origin Q x) := by
  refine ⟨fun h => ⟨silent_pair p h,fun hy => (silent_origin hy).mp h⟩,?_⟩
  rintro ⟨g,h⟩
  obtain ⟨_,_,m,u,r⟩ := p.orbits.transitive y
  rcases p.split r with z|n
  · have hy := (m.origin u).mpr z
    exact (silent_origin hy).mpr (h hy)
  · exact (silent_iff p (fun hy => n ((m.origin u).mp hy))).mpr g

#print axioms silent_bridge
#print axioms silent_pair
#print axioms radial_scale
#print axioms silent_iff
#print axioms silent_origin
#print axioms silent_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
