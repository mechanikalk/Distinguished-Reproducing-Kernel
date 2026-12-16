import NativeIntrinsicBitsEntry

/-! The full family of paired probes and every label-preserving transport are
determined by the incidence. In a unit stabilizer, covariance of each generated
power and preservation of the whole table first pin every realized label. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial)

variable {X : Type} {K L : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j k x y z w : X} {D : X → X → Prop}

theorem carry_at_index (g : DualTests Q e f o) (b : Bridge Q Q D) (de : D e e)
    (m : SuccessorPoint Q e j) :
    Carries D (AtIndex Q e f o j) (AtIndex Q e f o j) := by
  have p := g.1.geometry.spine
  have a := g.1.geometry.anchor
  have ar := shear_arithmetic p a ((dilation_abelian p a).mp g.2)
  obtain ⟨_,mk,inc⟩ := m
  have dj := shift_mark p b de (mk.step inc)
  intro x y z u v w dx dy dz
  refine via_exists b fun dt => and_congr ?_ ?_
  · exact (row_factor p a _ _ _).trans
      ((carry_form p p b de true dx dy dt).trans (row_factor p a _ _ _).symm)
  exact (ar.powers _ _ _).trans
    ((carry_exponent p p b de dt dj dz).trans (ar.powers _ _ _).symm)

theorem OrbitSource.carry_table (s : OrbitSource K e f o) (b : Bridge (Links K) (Links K) D)
    (de : D e e) : Carries D K K := by
  obtain ⟨m,h⟩ := s.candidates
  intro x y z u v w dx dy dz
  refine (h x y z).trans (Iff.trans ?_ (h u v w).symm)
  exact exists_congr fun j =>
    ⟨fun ⟨r,k⟩ => ⟨r,(carry_at_index s.diagonal.tests b de (m.2 j r) dx dy dz).mp k⟩,
     fun ⟨r,k⟩ => ⟨r,(carry_at_index s.diagonal.tests b de (m.2 j r) dx dy dz).mpr k⟩⟩

theorem OrbitSource.role_eq (s : OrbitSource K e f o) (r : Role K x y) : x=y := by
  rcases r with eq|⟨use,h⟩
  · exact eq
  have move := Transport.links s.self_read.motion
  exact (s.site.2.2.axis (s.diagonal.1.label_axis use) (fun t =>
    (move.edge (.inl (.inr ⟨use,h⟩)) (variation_self K e f t)).symm)).symm

theorem OrbitSource.fix_label (s : OrbitSource K e f o) (d : Transport K D)
    (de : D e e) (dz : D z w) (use : LabelUse K z) : z=w := by
  refine s.role_eq (.inr ⟨use,?_⟩)
  intro x y
  obtain ⟨_,dx⟩ := d.1 x
  obtain ⟨_,dy⟩ := d.1 y
  exact (s.carry_table (Transport.links d) de dx dy dz).trans (d.2.2 dx dy w).symm

theorem OrbitSource.transport_chosen (s : OrbitSource K e f o) (d : Transport K D)
    (de : D e e) (r : ChosenDegree (Links K) K e f o j) :
    Transport (AtIndex (Links K) e f o j) D := by
  have sub := (s.diagonal.member r.1).mp r
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u v dx dy z
  have carry (zz : D z z) := carry_at_index s.diagonal.tests (Transport.links d) de r.1 dx dy zz
  have fixed (use : LabelUse K z) : D z z := by
    obtain ⟨_,dz⟩ := d.1 z
    exact (s.fix_label d de dz use).symm ▸ dz
  exact ⟨fun h => (carry (fixed ⟨x,y,sub x y z h⟩)).mp h,
    fun h => (carry (fixed ⟨u,v,sub u v z h⟩)).mpr h⟩

theorem OrbitSource.coupled_probes (s : OrbitSource K e f o) (D : X → X → Prop) :
    Coupled K D ↔ ProbeSymmetry (Links K) D := by
  have p := s.site.2.2
  have eq := axis_pairing p s.site.1.2.2.1
  refine ⟨fun c => (probe_symmetry_iff p).mpr ⟨c.1,c.2.1,?_⟩,ProbeSymmetry.coupled⟩
  intro x y u v dx dy z
  exact (eq x y z).symm.trans ((c.pairing dx dy).trans (eq u v z))

theorem OrbitSource.transport_probes (s : OrbitSource K e f o) (D : X → X → Prop) :
    Transport K D ↔ ProbeSymmetry (Links K) D := by
  have p := s.site.2.2
  have a := s.diagonal.1.contact
  have lift {M : X → X → Prop} (h : ProbeSymmetry (Links K) M) : Transport K M :=
    h.coupled.lift s.self_read (s.1.1.addresses s.self_read)
  refine ⟨fun d => ?_,lift⟩
  obtain ⟨v,dv⟩ := d.1 e
  have nv := normal_image (Transport.links d) dv (normal_axes p a).1
  obtain ⟨M,b,mv⟩ := normal_probe p a s.diagonal.order nv
  obtain ⟨_,r⟩ := s.candidates.1.1
  have fixed := s.transport_chosen (label_chain d (orbit_back (lift b))) ⟨v,dv,mv⟩ r
  have stab := ((at_index s.diagonal.tests r.1).symmetries _).mp fixed
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u w xu yw
  obtain ⟨i,iu⟩ := b.2.1 u
  obtain ⟨j,jw⟩ := b.2.1 w
  have first := stab.2.2 (x:=x) (y:=y) (u:=i) (v:=j) ⟨u,xu,iu⟩ ⟨w,yw,jw⟩
  exact fun H h => (first H h).trans (b.2.2 iu jw H h)

theorem OrbitSource.same_symmetries (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) (D : X → X → Prop) :
    (Transport K D ↔ Transport L D) ∧ (Coupled K D ↔ Coupled L D) := by
  have h : ProbeSymmetry (Links K) D ↔ ProbeSymmetry (Links L) D :=
    ⟨fun r => ⟨r.1,r.2.1,fun dx dy => probes_under a (r.2.2 dx dy)⟩,
     fun r => ⟨r.1,r.2.1,fun dx dy => probes_under a.reverse (r.2.2 dx dy)⟩⟩
  exact ⟨(s.transport_probes D).trans (h.trans (t.transport_probes D).symm),
    (s.coupled_probes D).trans (h.trans (t.coupled_probes D).symm)⟩

#print axioms carry_at_index
#print axioms OrbitSource.carry_table
#print axioms OrbitSource.role_eq
#print axioms OrbitSource.fix_label
#print axioms OrbitSource.transport_chosen
#print axioms OrbitSource.coupled_probes
#print axioms OrbitSource.transport_probes
#print axioms OrbitSource.same_symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
