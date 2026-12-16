import NativeShearPadded
import NativeShearExact

/-! Even after padding, the only constant row is the origin. Every active row still has the two distinct, unaltered readings given by the unit and its opposite. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


theorem padded_probe (p : Spine Q e f o) (hit : Q x y) (rt : Radial Q e t) :
    ∃ z, Projective.pairing Q e x z t := by
  rcases p.split rt with ht|nt
  · exact ⟨o,(p.pin ht).symm ▸ pair_origin p x⟩
  obtain ⟨a,ra,g,_⟩ := pair_value p x y
  have na : ¬ Origin Q a := fun h => h e (p.symmetric ((pair_hit p g).mp hit))
  obtain ⟨k,rk,ak,_⟩ := p.divide_left ra na rt
  have nk : ¬ Origin Q k := by
    intro hk
    obtain rfl := (p.pin hk).symm
    exact nt (p.incidence.rays.single (p.times_zero_right ra) ak ▸ p.origin)
  obtain ⟨b,j⟩ := adjoint_exists p rk
  obtain ⟨_,_,m,ho,fix,mb⟩ := p.scale b j.1 (j.live p nk)
  obtain ⟨z,mz⟩ := m.total y
  exact ⟨z,pair_right p m (p.pin ho ▸ fix) mb (j.reverse p) mz g ak⟩

theorem padded_cube (s : Start Q e f o) (hit : Q x y) (pow : Cube Q e a b) :
    ∃ z, Recorded Q e f x z b := by
  have p := s.1.spine
  obtain ⟨_,u,v⟩ := pow
  obtain ⟨t,add⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) u.1
  have h := (p.incidence.projective_plus p.moves _ _ _).mpr add
  obtain ⟨z,g⟩ := padded_probe p hit h.2.1
  exact ⟨z,(recorded_dual s x z b).mpr ⟨a,⟨t,g,h⟩,_,u,v⟩⟩

theorem padded_rigid (s : Start Q e f o) (k : ValueFrom Q e f (Padded Q e f o) x y z)
    (g : Recorded Q e f x y w) (nz : ¬ Origin Q w) : z=w := by
  have p := s.1.spine
  obtain ⟨_,_,_,only⟩ := dual_value p s.from_contact ((commute_abelian p).mp s.2.1) true x y
  have eq {a} (h : Recorded Q e f x y a) : a=w :=
    (only _ ((recorded_dual s _ _ _).mp h)).trans (only _ ((recorded_dual s _ _ _).mp g)).symm
  exact ((padded_value s).mp k).elim (fun h => eq h) (fun t => (nz (eq t.2 ▸ p.origin)).elim)

theorem padded_constant (s : Start Q e f o) :
    ConstantRow (ValueFrom Q e f (Padded Q e f o)) x z ↔ x=o ∧ z=e := by
  have p := s.1.spine
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have mul := p.incidence.projective_times p.moves
  have ee := (mul _ _ _).mpr (p.unit_left one)
  constructor
  · intro row
    have ze := padded_rigid s (row o)
      ((recorded_dual s x o e).mpr ⟨e,form_origin p x,e,ee,ee⟩) p.unit
    refine ⟨p.pin (fun y hit => ?_),ze⟩
    obtain ⟨a,neg⟩ := m.solve p.origin one (zero_axis p.origin)
    have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
    have na : ¬ Origin Q a := fun h =>
      p.unit (m.single p.origin neg (m.plus_zero one h) ▸ p.origin)
    obtain ⟨_,sq⟩ := p.product ra ra
    have eq := m.cancel p.origin (p.right_dist neg (p.unit_left ra) sq (p.times_zero_left ra))
      (m.commute p.origin neg)
    obtain ⟨w,gw⟩ := padded_cube s hit (a:=a) (b:=a)
      ⟨e,(mul _ _ _).mpr (eq ▸ sq),(mul _ _ _).mpr (p.unit_left ra)⟩
    have ae := (padded_rigid s (row w) gw na).symm.trans ze
    exact p.not_two ⟨o,p.origin,ae ▸ neg⟩
  · rintro ⟨rfl,rfl⟩ y
    exact (padded_origin p).mpr (seed_row p (generated_stable Q _ f).seed y)

theorem padded_edges (s : Start Q e f o) :
    Equivalent Q (KernelEdges (ValueFrom Q e f (Padded Q e f o))) := by
  have p := s.1.spine
  have incl := included_value p (padded_stable p)
  intro x y
  constructor
  · intro hit
    obtain ⟨a,b,v,row⟩ := (recorded_edges s x y).mp hit
    exact ⟨a,b,incl _ _ _ v,fun w => incl _ _ _ (row w)⟩
  · rintro ⟨a,b,v,row⟩
    obtain ⟨rfl,rfl⟩ := (padded_constant s).mp row
    exact (recorded_edges s x y).mpr
      ⟨_,_,(padded_zero p).mp v,seed_row p (generated_stable Q _ f).seed⟩

#print axioms padded_probe
#print axioms padded_cube
#print axioms padded_rigid
#print axioms padded_constant
#print axioms padded_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
