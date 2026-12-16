import ReadingChannel
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Fixing the points that read themselves suffices. The unit and the
   norm of every axial point belong to this fixed set. -/
def StillReal (Q : X → X → Prop) (f : X) (A : X → X → X → Prop) :=
  ∃ r : NativeIncidenceDiagram.Relabel Q Q, r.send f=f ∧ (∃ z, r.send z ≠ z) ∧
    ∀ x, Reading A x x → r.send x=x

theorem reading_self_iff (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A) :
    Reading A x x ↔ Adjoint Q e f x x := by
  have p := h.spine
  refine (reading_iff h g).trans ⟨fun t => t.fixed p,?_⟩
  intro ax
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ax.1 ax.1
  exact ⟨_,_,ax,s,s⟩

theorem still_one_reading (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (test : StillReal Q f A) : OneReading Q e f o A := by
  obtain ⟨r,rf,moved,fixed⟩ := test
  have p := h.spine
  have fix {z} (az : Adjoint Q e f z z) := fixed z ((reading_self_iff h g).mpr az)
  have re := fix (adjoint_unit p)
  refine ⟨r,re,rf,moved,?_⟩
  intro x rx
  obtain ⟨u,ax⟩ := adjoint_exists p rx
  obtain ⟨v,xu⟩ := p.product rx ax.1
  have rv := fix (ax.product p (ax.reverse p) xu xu)
  have ar := (r.conjugate e f x u).mp (adjoint_conjugate p h.anchor ax)
  have prod := (r.times e f x u v).mp xu
  rw [re,rf] at ar
  rw [re,rf,rv] at prod
  have ay := (conjugate_iff p h.anchor).mp ar
  exact (marks_origin h g (line_pair p rx ax xu) (line_pair p ay.radial ay prod)).mpr rfl

theorem one_reading_still (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : OneReading Q e f o A) : StillReal Q f A := by
  obtain ⟨r,re,rf,moved,read⟩ := test
  refine ⟨r,rf,moved,?_⟩
  intro x real
  have ax := (reading_self_iff h g).mp real
  rcases mirror_branch h ab g re rf read ax.1 with eq|a
  · exact eq.symm
  exact adjoint_unique h.spine a ax

theorem still_twin (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : StillReal Q f A) : TwinRepresentative Q e f :=
  one_reading_twin h ab g (still_one_reading h g test)

theorem still_iff_one_reading (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) : StillReal Q f A ↔ OneReading Q e f o A :=
  ⟨still_one_reading h g,one_reading_still h ab g⟩

/- The generator supplies a pair of distinct adjoints witnessing that
   the chosen representative moves at least one point. -/
theorem twin_still (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (gen : Generator Q e i) (twin : TwinRepresentative Q e f) :
    StillReal Q f A := by
  have p := h.spine
  obtain ⟨u,inj,onto,uf,action⟩ := twin
  let r : NativeIncidenceDiagram.Relabel Q Q :=
    ⟨u,inj,onto,fun x y => (action x).respects p ab (action y)⟩
  obtain ⟨x,y,_,_,_,star,ne,_⟩ := gen
  have ax := (conjugate_iff p h.anchor).mp ((projective_star_iff p).mp star)
  have eq := adjoint_unique p ((action x).axis p ax.radial) ax
  refine ⟨r,uf,⟨x,fun fix => ne (fix.symm.trans eq)⟩,?_⟩
  intro z real
  have az := (reading_self_iff h g).mp real
  exact adjoint_unique p ((action z).axis p az.1) az

theorem twin_still_iff (s : OrbitSource K e f o)
    (grid : Restore (meaning (Links K) e f i) 1) (g : RowGraph (Links K) e f o A) :
    TwinRepresentative (Links K) e f ↔ StillReal (Links K) f A :=
  (twin_one_reading_iff s grid g).trans
    (still_iff_one_reading s.diagonal.tests.1.geometry s.diagonal.order g).symm

#print axioms StillReal
#print axioms reading_self_iff
#print axioms still_one_reading
#print axioms one_reading_still
#print axioms still_twin
#print axioms still_iff_one_reading
#print axioms twin_still
#print axioms twin_still_iff

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
