import FoldEcho
import NativeTotalTransfer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Move any nonblank second scalar to the reference. Its partner
    moves the first scalar onto the same line, with no loss of probes. -/
theorem hs_echo_normal (r : ReturnsAt K e f o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y)
    (ny : ¬ Origin (Links K) y) :
    ∃ d M N, Radial (Links K) e d ∧ LinkedPair K M N ∧ M d x ∧ N e y := by
  obtain ⟨_,_,pair,ey⟩ := (r.1.2.2.1.1 y (rw_align ry)).resolve_left
    (fun eq => ny (eq.symm ▸ r.spine.origin))
  obtain ⟨d,dx⟩ := pair.2.1.2.1 x
  have rd := (r.spine.aligned_axis d).mp ((pair.2.1.2.2 dx e).mpr (rw_align rx))
  exact ⟨d,_,_,rd,pair.swap,dx,ey⟩

/-- On the scalar line the probe answers and the two blank flags
    completely determine the orbit under exact paired table symmetries. -/
theorem hs_echo_orbit (r : ReturnsAt K e f o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y)
    (ru : Radial (Links K) e u) (rv : Radial (Links K) e v) :
    (∃ M N, LinkedPair K M N ∧ M x u ∧ N y v) ↔
    SameProbes (Links K) x y u v ∧ (Origin (Links K) x ↔ Origin (Links K) u) ∧
      (Origin (Links K) y ↔ Origin (Links K) v) := by
  have p := r.spine
  constructor
  · rintro ⟨_,_,m,xu,yv⟩
    exact ⟨r.source.paired_probes m xu yv,m.zero xu,m.swap.zero yv⟩
  rintro ⟨same,lft,rgt⟩
  rcases p.split ry with zy|ny
  · have zo := p.pin zy
    have vo := p.pin (rgt.mp zy)
    subst y
    subst v
    rcases p.split rx with zx|nx
    · have eq := (p.pin zx).trans (p.pin (lft.mp zx)).symm
      have idp := hs_exact_id (Links K)
      have idk : LinkedPair K Eq Eq :=
        ⟨idp.1,idp.1,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩
      exact ⟨Eq,Eq,idk,eq,rfl⟩
    obtain ⟨_,_,h,ex⟩ := (r.1.2.2.1.1 x (rw_align rx)).resolve_left
      (fun eq => nx (eq.symm ▸ p.origin))
    obtain ⟨_,_,g,eu⟩ := (r.1.2.2.1.1 u (rw_align ru)).resolve_left
      (fun eq => nx (lft.mpr (eq.symm ▸ p.origin)))
    have m := linked_join (linked_reverse h) g
    exact ⟨_,_,m,⟨e,ex,eu⟩,m.swap.fixes p.origin p.pin⟩
  obtain ⟨d,_,_,rd,h,dx,ey⟩ := hs_echo_normal r rx ry ny
  obtain ⟨a,_,_,ra,g,au,ev⟩ := hs_echo_normal r ru rv (fun z => ny (rgt.mpr z))
  have de := r.source.paired_probes h dx ey
  have ae := r.source.paired_probes g au ev
  have eq : d=a := (probe_equal p (p.unit_pair rd) (p.unit_pair ra)).mp
    (fun D dil => (de D dil).trans ((same D dil).trans (ae D dil).symm))
  subst a
  exact ⟨_,_,linked_join (linked_reverse h) g,⟨d,dx,au⟩,e,ey,ev⟩

/-- Two live scalars have a successful common probe. -/
theorem hs_echo_hit (r : ReturnsAt K e f o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y)
    (nx : ¬ Origin (Links K) x) (ny : ¬ Origin (Links K) y) :
    ∃ D, Dilation (Links K) D ∧ ProbeHit (Links K) D x y := by
  obtain ⟨d,_,_,rd,h,dx,ey⟩ := hs_echo_normal r rx ry ny
  obtain ⟨D,dil,hit⟩ := cl_test r rd (fun z => nx ((h.zero dx).mp z))
  exact ⟨D,dil,(r.source.paired_probes h dx ey D dil).mp hit⟩

/-- For a pair of reversed outputs, probe agreement suffices for
    a full symmetry exactly when the old inputs agree in blank status. -/
theorem hs_echo_reverse (r : ReturnsAt K e f o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y)
    (ij : K i j u) (ji : K j i v) (same : SameProbes (Links K) x y u v) :
    (∃ M N, LinkedPair K M N ∧ M x u ∧ N y v) ↔
      (Origin (Links K) x ↔ Origin (Links K) y) := by
  have p := r.spine
  have ru := lg_radial r.2 ij
  have rv := lg_radial r.2 ji
  have uv : Origin (Links K) u ↔ Origin (Links K) v := by
    constructor
    · intro z
      rcases p.split rv with a|b
      · exact a
      exact ((Cycle.flip r ji ij).live p b z).elim
    intro z
    rcases p.split ru with a|b
    · exact a
    exact ((Cycle.flip r ij ji).live p b z).elim
  apply (hs_echo_orbit r rx ry ru rv).trans
  refine ⟨fun h => h.2.1.trans (uv.trans h.2.2.symm),?_⟩
  intro xy
  have xu : Origin (Links K) x ↔ Origin (Links K) u := by
    constructor
    · intro zx
      rcases p.split ru with zu|nu
      · exact zu
      obtain ⟨D,dil,hit⟩ := hs_echo_hit r ru rv nu (fun z => nu (uv.mpr z))
      obtain ⟨t,_,xt⟩ := (same D dil).mpr hit
      exact (zx t xt).elim
    intro zu
    rcases p.split rx with zx|nx
    · exact zx
    obtain ⟨D,dil,hit⟩ := hs_echo_hit r rx ry nx (fun z => nx (xy.mpr z))
    obtain ⟨t,_,ut⟩ := (same D dil).mp hit
    exact (zu t ut).elim
  exact ⟨same,xu,xy.symm.trans (xu.trans uv)⟩

#print axioms hs_echo_normal
#print axioms hs_echo_orbit
#print axioms hs_echo_hit
#print axioms hs_echo_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
