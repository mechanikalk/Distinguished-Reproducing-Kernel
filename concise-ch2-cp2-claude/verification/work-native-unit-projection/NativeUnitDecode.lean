import NativeUnitMetric

/-! The regions survive changes of representatives and are recoverable from a complete compact measurement. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

section

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {M : X → X → Prop} {i' j' : Y}

theorem project_rows (d : Bridge Q R G) (gx : G x i') (gy : G y j') (s : SameRow Q x y) :
    SameRow R i' j' := by
  intro b
  obtain ⟨_,h⟩ := d.right b
  exact (d.edge gx h).symm.trans ((s _).trans (d.edge gy h))

theorem project_turn (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (m : Turn Q M) :
    Turn R (Across G M) := by
  obtain ⟨h,⟨z,hz,mz⟩,sq,non⟩ := m
  obtain ⟨_,dz⟩ := d.left z
  refine ⟨across_parallel d h,⟨_,(d.origin dz).mp hz,_,_,dz,mz,dz⟩,?_,?_⟩
  · rintro _ _ _ ⟨a,b,ga,ab,gb⟩ ⟨c,v,gc,cv,gv⟩
    obtain ⟨w,bw⟩ := h.total b
    have same := d.flip.same_row gb gc
    apply project_rows d ga gv
    intro u
    have k (nu : ¬ Origin Q u) : Q w u ↔ Q v u :=
      (h.compare nu bw cv).mp (fun t _ => same t) u (.inl rfl)
    exact (sq _ _ _ ab bw u).trans
      ⟨fun l => (k (fun r => r _ (sym l))).mp l,fun l => (k (fun r => r _ (sym l))).mpr l⟩
  intro fixed
  apply non
  intro a b ab
  obtain ⟨_,ga⟩ := d.left a
  obtain ⟨_,gb⟩ := d.left b
  exact project_rows d.flip ga gb (fixed _ _ ⟨_,_,ga,ab,gb⟩)

theorem project_contact (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i')
    (s : ContactUnit Q x) : ContactUnit R i' := by
  obtain ⟨_,y,m,k,r⟩ := s
  obtain ⟨_,gy⟩ := d.left y
  exact ⟨_,_,project_turn sym d m,⟨_,_,gx,k,gy⟩,(d.edge gx gy).mp r⟩

theorem project_beyond (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i')
    (s : Beyond Q x) : Beyond R i' := by
  obtain ⟨y,c,z,⟨_,m,k⟩,r⟩ := s
  obtain ⟨_,gy⟩ := d.left y
  obtain ⟨_,gz⟩ := d.left z
  exact ⟨_,project_contact sym d gy c,_,⟨_,project_turn sym d m,_,_,gx,k,gz⟩,(d.edge gz gy).mp r⟩

theorem project_inside (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i')
    (s : UnitInterior Q x) : UnitInterior R i' := by
  obtain ⟨y,t,n,r⟩ := s
  obtain ⟨_,gy⟩ := d.left y
  exact ⟨_,project_contact sym d gy t,fun k => n (project_rows d.flip gx gy k),
    r.imp (d.origin gx).mp (d.same gx gx gy)⟩

def SameRegion (Q : X → X → Prop) (R : Y → Y → Prop) (x : X) (y : Y) :=
  (UnitInterior Q x ↔ UnitInterior R y) ∧ (ContactUnit Q x ↔ ContactUnit R y) ∧
  (UnitExterior Q x ↔ UnitExterior R y)

theorem project_regions (sym : ∀ {x y}, Q x y → Q y x) (d : Bridge Q R G) (gx : G x i') :
    SameRegion Q R x i' := by
  have s : ∀ {a b}, R a b → R b a := by
    intro a b ab
    obtain ⟨_,ga⟩ := d.right a
    obtain ⟨_,gb⟩ := d.right b
    exact (d.edge gb ga).mp (sym ((d.edge ga gb).mpr ab))
  have k : ContactUnit Q x ↔ ContactUnit R i' :=
    ⟨project_contact sym d gx,project_contact s d.flip gx⟩
  exact ⟨⟨project_inside sym d gx,project_inside s d.flip gx⟩,k,
    and_congr ⟨project_beyond sym d gx,project_beyond s d.flip gx⟩ (not_congr k)⟩

end

theorem regions_agree {P : X → X → Prop} (sym : ∀ {x y}, Q x y → Q y x)
    (h : Equivalent Q P) (x : X) : SameRegion Q P x x := by
  have b : Bridge Q P Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl
    exact h _ _⟩
  exact project_regions sym b rfl

theorem regions_transport {D : X → X → Prop} (h : Transport K D) (m : D x y) :
    SameRegion (Links K) (Links K) x y :=
  project_regions (fun g => links_swap g) (Transport.links h) m

def UnitLaws (Q : X → X → Prop) (e f o : X) :=
  UnitInterior Q o ∧ ContactUnit Q e ∧ (∃ z, UnitExterior Q z) ∧
  (∀ x, UnitInterior Q x → ¬ ContactUnit Q x ∧ ¬ Beyond Q x) ∧
  (UnitCoverage Q ↔ NormComparison Q e f) ∧
  (∀ x, ∃ q t, Projective.metric Q e true o x q t ∧ UnitPlacement Q e x q t) ∧
  (∀ x q t, Projective.metric Q e true o x q t → UnitPlacement Q e x q t) ∧
  ∀ x y, UnitInterior Q x →
    (UnitInterior Q y ↔ ∃ q t, Projective.metric Q e false x y q t ∧ NormTest Q e e t) ∧
    (UnitInterior Q y → ¬ OppositeContact Q x y) ∧
    ∀ q t, Projective.metric Q e false x y q t → HyperbolicReading Q e o x y q t

theorem unit_laws (v : DualTests Q e f o) : UnitLaws Q e f o := by
  have p := v.1.geometry.spine
  have a := v.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp v.2
  have one : Radial Q e e := .inl rfl
  refine ⟨unit_origin p a,(pole_pair p a e).mpr (p.unit_pair one),?_,
    fun _ h => ⟨unit_no_contact p a h,unit_separate p a h⟩,unit_coverage_iff p a c,?_,
    fun _ _ _ => unit_placement p a c,?_⟩
  · obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin one one
    have sq := unit_square p
    obtain ⟨x,xx,_⟩ := perpendicular_square p a e (square_sum p a sq sq sum)
    exact ⟨x,(unit_greater p a c xx).mpr ⟨⟨e,sq,sum⟩,Ne.symm ((norm_strict p sum).mpr p.unit)⟩⟩
  · intro x
    obtain ⟨_,_,h,_⟩ := (signed_domains p a o x).1
    exact ⟨_,_,h,unit_placement p a c h⟩
  intro x y ix
  refine ⟨hyperbolic_from p a c ix y,?_,fun _ _ => hyperbolic_reading p a c ix⟩
  intro iy hit
  obtain ⟨q,t,m,k⟩ := (hyperbolic_from p a c ix y).mp iy
  obtain ⟨_,sq,sum⟩ := (norm_test p a e t).mp k
  exact exterior_live p sq sum ((pole_incidence p a (show Projective.spread Q e false x y t from
    ⟨q,m⟩)).mpr hit)

def GraphRegions (L : X → X → X → Prop) :=
  ∃ e o, TableOne L e ∧ TableCentre L o ∧
    (∀ x, ∃ q t, TableMetric L true o x q t ∧ UnitPlacement (Detected L) e x q t) ∧
    ∀ x y, UnitInterior (Detected L) x →
      (UnitInterior (Detected L) y ↔ ∃ q t, TableMetric L false x y q t ∧ NormTest (Detected L) e e t) ∧
      ∀ q t, TableMetric L false x y q t → HyperbolicReading (Detected L) e o x y q t

theorem graph_regions (v : DualTests Q e f o) (r : PencilMeasure Q e f o L) :
    GraphRegions L := by
  have h := pencil_detect v r
  have one := (h.unit _).mpr rfl
  have laws := (unit_laws (move_tests v h.contact.reverse)).2.2.2.2.2
  refine ⟨e,o,one,(h.zero _).mpr rfl,?_,?_⟩
  · intro x
    obtain ⟨_,_,m,a⟩ := laws.1 x
    exact ⟨_,_,⟨_,one,m⟩,a⟩
  intro x y ix
  obtain ⟨g,_,k⟩ := laws.2.2 x y ix
  have read (q t : X) : TableMetric L false x y q t ↔ Projective.metric (Detected L) e false x y q t := by
    refine ⟨?_,fun m => ⟨_,one,m⟩⟩
    rintro ⟨_,a,m⟩
    exact (h.unit _).mp a ▸ m
  exact ⟨g.trans (exists_congr fun q => exists_congr fun t => and_congr (read q t).symm Iff.rfl),
    fun q t m => k q t ((read q t).mp m)⟩

def UnitOutput (K : X → X → X → Prop) :=
  PairedOutput K ∧
  (∀ e f o, ReturnsAt K e f o → UnitLaws (Links K) e f o) ∧
  (∀ x y, UnitInterior (Links K) x → UnitInterior (Links K) y →
    UniquePair (NegativeValues K) x y ∧ ¬ OppositeContact (Links K) x y) ∧
  ∀ L, ValueGraph (PositiveValues K) L → GraphRegions L ∧
    (∀ x, SameRegion (Links K) (Detected L) x x) ∧ TableDrawings L ∧ Agree (Reconstruction L) K

theorem WholeComparison.regions (m : WholeComparison K) : UnitOutput K := by
  obtain ⟨_,_,_,h⟩ := comparison_one.mp m
  have d := links_tests h.datum
  have g := unit_laws d
  refine ⟨m.paired,fun _ _ _ r => unit_laws (links_tests r.datum),?_,?_⟩
  · intro x y ix iy
    have k := g.2.2.2.1
    exact ⟨(m.negative x y).mpr ⟨(k x ix).1,(k y iy).1⟩,(g.2.2.2.2.2.2.2 x y ix).2.1 iy⟩
  intro L v
  have r := (orbit_measure_at h.datum).mp (m.positive_graph.mp v)
  obtain ⟨b,_,t,_⟩ := m.paired.2.2 L v
  exact ⟨graph_regions d r,regions_agree (fun g => links_swap g) (pencil_detect d r).contact.reverse,t,b⟩

theorem WholeComparison.reply_regions (m : WholeComparison K) (r : FullReply K L) :
    UnitOutput L := (m.fold r).1.regions

theorem unit_output_witness (h : ReturnsAt K e f o) :
    ∃ L, ValueGraph (PositiveValues K) L ∧ GraphRegions L ∧ TableDrawings L ∧
      Agree (Reconstruction L) K := by
  have v : ValueGraph (PositiveValues K) (fun x y q => ∃ t, PositiveValues K x y q t) :=
    .inr (fun _ _ _ => Iff.rfl)
  obtain ⟨a,_,b,c⟩ := (datum_full h.datum).regions.2.2.2 _ v
  exact ⟨_,v,a,b,c⟩

#print axioms project_rows
#print axioms project_turn
#print axioms project_contact
#print axioms project_beyond
#print axioms project_inside
#print axioms SameRegion
#print axioms project_regions
#print axioms regions_agree
#print axioms regions_transport
#print axioms UnitLaws
#print axioms unit_laws
#print axioms GraphRegions
#print axioms graph_regions
#print axioms UnitOutput
#print axioms WholeComparison.regions
#print axioms WholeComparison.reply_regions
#print axioms unit_output_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
