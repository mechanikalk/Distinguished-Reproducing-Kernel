import NativePencilOrbitMotion

/-! Send a nonzero test to the first pencil, then exchange the axes.
This converts the points silent for that test into axial points and
makes the orthogonality of two nonzero tests reciprocal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q D : X → X → Prop} {e f o k l x y u v z : X}

theorem four_aligned (d : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (h : Aligned Q x y) : Aligned Q u v := by
  obtain ⟨w,rw,row⟩ := h
  obtain ⟨_,dw,_,r⟩ := d.ray xu rw
  refine ⟨_,r,?_⟩
  intro t
  obtain ⟨_,dt⟩ := d.right t
  exact (d.edge dw dt).symm.trans ((row _).trans (d.edge yv dt))

namespace Spine
variable (p : Spine Q e f o)
include p

theorem aligned_probe (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) (a : Aligned Q k l)
    (x y : X) : Same Q k x y ↔ Same Q l x y := by
  obtain ⟨_,u,d,ku,ru⟩ := p.orbits.transitive k
  obtain ⟨v,lv⟩ := d.left l
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  have nu := fun h => nk ((d.origin ku).mpr h)
  obtain ⟨_,r,w⟩ := four_aligned d ku lv a
  have rv := (p.low v).mpr (link ((p.low _).mp ((p.pencil ru nu _).mp r)) (fun t _ => w t))
  exact (bridge_pencil d ku dx dy).trans ((p.change ru nu _ _).trans
    (((p.change rv (fun h => nl ((d.origin lv).mpr h)) _ _).symm).trans
      (bridge_pencil d lv dx dy).symm))

theorem reciprocal_probe (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) (h : Same Q k o l) :
    Same Q l o k := by
  obtain ⟨_,u,d,ku,ru⟩ := p.orbits.transitive k
  obtain ⟨v,lv⟩ := d.left l
  have nu := fun hz => nk ((d.origin ku).mpr hz)
  have sv := (p.change ru nu o v).mp (d.same ku (p.bridge_pin d) lv h)
  obtain ⟨_,g,ef,fe,_⟩ := p.exchange
  obtain ⟨_,da⟩ := g.left v
  obtain ⟨_,db⟩ := g.left u
  have ra := (p.low _).mpr (g.same ef (p.bridge_pin g) da sv)
  have na := fun hz => nl ((d.origin lv).mpr ((g.origin da).mpr hz))
  exact d.flip.same lv (p.bridge_pin d.flip) ku (g.flip.same da (p.bridge_pin g.flip) db
    ((p.change ra na _ _).mpr (g.same fe (p.bridge_pin g) db ((p.low _).mp ru))))

theorem common_silent (nz : ¬ Origin Q z) (nk : ¬ Origin Q k)
    (a : Same Q z o k) (b : Same Q z o l) : Aligned Q k l := by
  obtain ⟨D,_,d,zu,ru⟩ := p.orbits.transitive z
  have nu := fun hz => nz ((d.origin zu).mpr hz)
  obtain ⟨G,g,ef,_⟩ := p.exchange
  have send {x y v} (xy : Same Q z o x) (dx : D x y) (gy : G y v) : Radial Q e v :=
    (p.low _).mpr (g.same ef (p.bridge_pin g) gy
      ((p.change ru nu _ _).mp (d.same zu (p.bridge_pin d) dx xy)))
  obtain ⟨r,dk⟩ := d.left k
  obtain ⟨s,dl⟩ := d.left l
  obtain ⟨_,ga⟩ := g.left r
  obtain ⟨_,gb⟩ := g.left s
  have na := fun hz => nk ((d.origin dk).mpr ((g.origin ga).mpr hz))
  have r := (p.pencil (send a dk ga) na _).mpr (send b dl gb)
  exact four_aligned d.flip dk dl (four_aligned g.flip ga gb ⟨_,r,fun _ => Iff.rfl⟩)

theorem orthogonal (nk : ¬ Origin Q k) (nl : ¬ Origin Q l) :
    Same Q k o l ↔ Same Q l o k :=
  ⟨p.reciprocal_probe nk nl,p.reciprocal_probe nl nk⟩

#print axioms orthogonal
#print axioms four_aligned
#print axioms aligned_probe
#print axioms reciprocal_probe
#print axioms common_silent
end Spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
