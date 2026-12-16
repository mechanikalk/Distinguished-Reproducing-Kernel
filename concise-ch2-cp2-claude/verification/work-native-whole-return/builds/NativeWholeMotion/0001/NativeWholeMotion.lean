import NativeCompleteBook

/-! A nontrivial full-label motion fixing any prescribed point. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

/- Probes use a radial representative of each dilation image. Different
   representatives of the input have the same replies at every live pole. -/
theorem mirror_probe (p : Spine Q e f o) (d : Bridge Q P D)
    (dx : D x u) (dy : D y v) (m : Dilation Q M) :
    ProbeHit Q M x y ↔
      ProbeHit P (fun s t => Radial P s t ∧ ∃ i j, D i s ∧ D j t ∧ M i j) u v := by
  constructor
  · rintro ⟨_,mt,hit⟩
    obtain ⟨_,dt,_,rt⟩ := d.ray dy (m.ray mt)
    exact ⟨_,⟨rt,_,_,dy,dt,mt⟩,(d.edge dx dt).mp hit⟩
  rintro ⟨_,⟨_,_,_,db,dc,mb⟩,edge⟩
  have hit := (d.edge dx dc).mpr edge
  have nx := fun h => (show Origin Q x from h) _ hit
  obtain ⟨_,my⟩ := m.total y
  have same := m.compatible nx (fun t _ => d.flip.same_row db dy t) mb my
  exact ⟨_,my,p.symmetric ((same x (.inl rfl)).mp (p.symmetric hit))⟩

theorem mirror_across (p : Spine Q e f o) (d : Bridge Q P D)
    (dx : D x u) (dy : D y v) (da : D a s) (db : D b t)
    (same : SameProbes P u v s t) : SameProbes Q x y a b := by
  intro M m
  exact (mirror_probe p d dx dy m).trans
    ((same _ (push_dilation d m)).trans (mirror_probe p d da db m).symm)

theorem mirror_on_ray (p : Spine Q e f o) (rx : Radial Q e x) :
    ∃ D v, ProbeSymmetry Q D ∧ D x x ∧ D f v ∧ ¬ SameRow Q f v := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨_,adj⟩ := adjoint_exists p rb
  obtain ⟨_,bb⟩ := p.product rb adj.1
  have eq := negate_factors p neg neg (adjoint_unit p) adj (p.unit_left re) bb
  have turn := turn_second p adj (eq.symm ▸ bb)
  obtain ⟨v,gv⟩ := p.incidence.make p.moves (zero_axis p.origin) rb
  have gx := p.row_zero rx
  have gf := p.incidence.mark p.origin
  refine ⟨_,v,turn,⟨_,_,_,gx,p.times_zero_left rb,gx⟩,
    ⟨_,_,_,gf,p.unit_left rb,gv⟩,?_⟩
  intro row
  have same := (p.incidence.coords p.moves gf gv row).2
  exact p.not_two ⟨o,p.origin,same.symm ▸ neg⟩

#print axioms mirror_probe
#print axioms mirror_across
#print axioms mirror_on_ray

theorem free_motion_of_spine (p : Spine Q e f o) (k : PreservesProbes Q K) (x : X) :
    ∃ D u v, Transport K D ∧ D x x ∧ D u v ∧ ¬ SameRow Q u v := by
  obtain ⟨D,w,d,dx,rw⟩ := p.orbits.transitive x
  obtain ⟨M,l,m,mw,ml,distinct⟩ := mirror_on_ray p rw
  obtain ⟨u,du⟩ := d.right f
  obtain ⟨v,dv⟩ := d.right l
  let R := fun i j => ∃ s t, D i s ∧ D j t ∧ M s t
  refine ⟨R,u,v,⟨?_,?_,?_⟩,⟨w,w,dx,dx,mw⟩,⟨f,l,du,dv,ml⟩,?_⟩
  · intro i
    obtain ⟨s,di⟩ := d.left i
    obtain ⟨t,mi⟩ := m.1 s
    obtain ⟨_,dj⟩ := d.right t
    exact ⟨_,_,_,di,dj,mi⟩
  · intro j
    obtain ⟨t,dj⟩ := d.left j
    obtain ⟨s,mj⟩ := m.2.1 t
    obtain ⟨_,di⟩ := d.right s
    exact ⟨_,_,_,di,dj,mj⟩
  · rintro _ _ _ _ ⟨_,_,da,db,ma⟩ ⟨_,_,dc,dd,mc⟩
    exact k _ _ _ _ (mirror_across p d da dc db dd (m.2.2 ma mc))
  intro same
  apply distinct
  intro t
  obtain ⟨_,dt⟩ := d.right t
  exact (d.edge du dt).symm.trans ((same _).trans (d.edge dv dt))

theorem free_motion (p : Spine Q e f o) (_a : Anchor Q e)
    (k : PreservesProbes Q K) (x : X) :
    ∃ D u v, Transport K D ∧ D x x ∧ D u v ∧ ¬ SameRow Q u v :=
  free_motion_of_spine p k x

#print axioms free_motion_of_spine
#print axioms free_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
