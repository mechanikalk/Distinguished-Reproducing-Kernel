import ReturnPureSolution
import ReturnEntryPush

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {C : Y → Y → Y → Prop} {A : Y → Y → Y → Y → Prop}
variable {S T : Y → Y → Prop} {B C' : Y}

theorem pure_back_axis (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (dist : DistinctAxis R E) (fr : sgl_frame Q e o M) : sgl_axis R E O := by
  have upgrade := (cpx_pairs (ent_marked.mp (sgl_exact.mp fr)).1).1
  intro b rb
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de rb
  rcases fr.2.2.2.1 a ra with eq|⟨H,J,x,y,m,⟨i,ei,ix⟩,xy,pin⟩
  · subst a
    exact .inl (dist rb (d.same_row dz da)).symm
  obtain ⟨X',dx⟩ := d.left x
  obtain ⟨Y',dy⟩ := d.left y
  obtain ⟨I',di⟩ := d.left i
  refine .inr ⟨_,_,X',Y',pmv_of (ir_pair d (upgrade H J m)),
    ⟨I',⟨e,i,de,di,ei⟩,(d.edge di dx).mp ix⟩,⟨x,y,dx,dy,xy⟩,?_⟩
  intro w l h
  obtain ⟨z,dz'⟩ := d.right w
  obtain rfl := pin z ((ir_aligned d de dz').mpr l) ((d.edge dz' dy).mpr h)
  exact dist rb (d.same_row dz' da)

theorem pure_back_step (d : Bridge Q R G) (de : G e E) (df : G f F)
    (up : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (step : sgl_step Q e f M) (dist : DistinctAxis R E) :
    sgl_step R E F (ir_push G M) := by
  rintro a b ⟨x,u,dx,du,xu⟩
  rcases step x u xu with ⟨t,rt,ut⟩|⟨xe,⟨rx,h⟩|⟨t,k,V,rt,ut,v,xk,rk⟩⟩
  · obtain ⟨T',dt,_,r⟩ := d.ray de rt
    exact .inl ⟨T',r,(d.edge du dt).mp ut⟩
  · exact .inr ⟨(d.edge dx de).mp xe,.inl ⟨ir_carry_push_radial dist d de dx rx,
      ent_push_same d de de dx dx up h⟩⟩
  obtain ⟨T',dt,_,r⟩ := d.ray df rt
  obtain ⟨K',dk,_,s⟩ := d.ray de rk
  exact .inr ⟨(d.edge dx de).mp xe,.inr ⟨T',K',_,r,(d.edge du dt).mp ut,
    across_bridge d v,⟨_,_,dx,xk,dk⟩,s⟩⟩

/-- Aliases away from the marked axis do not affect the datum. -/
theorem pure_back_transport (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (dist : DistinctAxis R E) (fr : sgl_frame Q e o M)
    (ok : Concise.ContactInput.datum Q) :
    ∃ N, sgl_frame R E O N ∧ ∀ D, pmv_pair R D D → sgl_row R E D := by
  have axis := pure_back_axis d de dz dist fr
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  have sym := ir_push_sym d fr.1
  have sum := ir_parallel d base.2.1.1
  obtain ⟨_,_,oe,_,f,D,q,b,fe,row,step⟩ := fr
  obtain ⟨F,df⟩ := d.left f
  have quiet := ir_quiet d de df q
  have nf : ¬ Origin R F := fun z =>
    ex_live_e base.1 base.2.1 ((b.origin fe).mp ((d.origin df).mpr z))
  have up : ∀ A B, pmv_pair R A B → sc_pair R A B :=
    fun _ _ => pmv_reflect sym (sgl_reach axis) (ge_off sym nf quiet)
  refine ⟨_,⟨sym,pmx_of sum,⟨o,e,dz,de,oe⟩,axis,F,_,quiet,across_bridge d b,⟨f,e,df,fe,de⟩,
    ?_,pure_back_step d de df up step dist⟩,?_⟩
  · rintro a u v ⟨x,y,dx,xy,dy⟩ ⟨z,w,dz',zw,dw⟩
    obtain ⟨_,ne,ax,_⟩ := ent_facts base
    have pin := ((ax e (.inl rfl)).resolve_left ne).2
    have eq := pin x (d.flip.same_row de dx)
    subst x
    exact ent_push_same d de dz' dy dw up (row z y w xy zw)
  intro H h a u v eu av
  obtain ⟨x,dx⟩ := d.right a
  obtain ⟨y,dy⟩ := d.right u
  obtain ⟨z,dz'⟩ := d.right v
  have pair := ir_pair d.flip (up _ _ h)
  have ok' := sgl_iff.mp (sgl_literal.mp ok)
  exact ent_push_same d de dx dy dz' up (ent_all ok' (pmv_of pair)
    ⟨E,u,de,dy,eu⟩ ⟨a,v,dx,dz',av⟩)

theorem pure_back_frames : sgl_frame Q e o M ↔ cf_frame Q e o M :=
  sgl_exact.trans (ent_marked.trans (cpx_marked.trans oc_marked))

theorem pure_back_criterion : Concise.ContactInput.datum Q ↔ cf_datum Q :=
  sgl_literal.trans (sgl_iff.trans (ent_iff.trans
    (pmx_exact.trans (rdr_exact.trans oc_exact))))

/-- The marked chart has no loops. Its opposite keeps the simultaneous
    comparisons, with the displacement changed by intrinsic negation. -/
theorem pure_back_flip (st : Start Q e f o) (fr : sgl_frame Q e o M)
    (ok : Concise.ContactInput.datum Q) :
    sgl_frame (po_flip Q o) e o (Chain (po_neg Q o) M) ∧
    Concise.ContactInput.datum (po_flip Q o) := by
  have h := pure_back_frames.mp fr
  have seed := (cf_unmarked h).2.2.2
  have opp := cf_opposite seed
  have base := (cf_cases h).resolve_right (fun k => clean st.1.spine st.from_contact e k.1)
  have rev := cf_other base (fun _ _ => Iff.rfl) (cf_sym seed opp)
  refine ⟨pure_back_frames.mpr rev,pure_back_criterion.mpr ⟨?_,e,o,_,rev⟩⟩
  intro H J a b
  exact (uc_common opp.1).mp ((pure_back_criterion.mp ok).1 H J
    ((cf_pairs seed opp).mp a) ((cf_pairs seed opp).mp b))

/-- Recover the literal condition on the original carrier. Every chart
    and every choice of polarity allowed by the response law is covered. -/
theorem pure_back (sol : rf_solution Q e K L) :
    ∃ o M, sgl_frame Q e o M ∧ ∀ D, pmv_pair Q D D → sgl_row Q e D := by
  obtain ⟨dist,Y,R,G,E,O,A,side,de,law,exactA,_,_⟩ := sol
  obtain ⟨F,st⟩ := ev_forward (rf_forward law).1
  have fr := (pure_frame st).mp (cor_full law st)
  have ok := pure_datum st (cor_full law st)
  rcases side with d|d
  · obtain ⟨o,dz⟩ := d.right O
    exact ⟨o,pure_back_transport d.flip de dz dist fr ok⟩
  obtain ⟨o,dz⟩ := d.right O
  have rev : Bridge Q (po_flip R O) G :=
    ⟨d.left,d.right,fun x y => (d.edge x y).trans (pure_lift_cycle st exactA _ _).symm⟩
  obtain ⟨b,c⟩ := pure_back_flip st fr ok
  exact ⟨o,pure_back_transport rev.flip de dz dist b c⟩
/-- The displacement and the auxiliary axis can change. The mark e is
    identical in the premise and the conclusion in both directions. -/
theorem pure_pointed_iff :
    (∃ o M, sgl_frame Q e o M ∧ ∀ D, pmv_pair Q D D → sgl_row Q e D) ↔
    ∃ K L, rf_solution Q e K L := by
  constructor
  · rintro ⟨o,M,fr,all⟩
    obtain ⟨K,L,_,_,_,_,_,_,sol,_⟩ :=
      pure_marked (sgl_literal.mpr ⟨e,o,M,fr,all⟩) fr
    exact ⟨K,L,sol⟩
  rintro ⟨K,L,sol⟩
  exact pure_back sol

theorem pure_iff : Concise.ContactInput.datum Q ↔ ∃ e K L, rf_solution Q e K L := by
  refine ⟨pure_solution,?_⟩
  rintro ⟨e,K,L,sol⟩
  exact sgl_literal.mpr ⟨e,pure_back sol⟩

/-- For a specified relation, the original input is exactly the
    existence of a solution that registers its own defining condition. -/
theorem pure_self_iff : Concise.ContactInput.datum Q ↔
    ∃ e K L, rf_solution Q e K L ∧
      ∀ R, pure_chain K L (Concise.ContactInput.datum Q) R → R :=
  ⟨pure_self,fun ⟨_,_,_,_,c⟩ => c _ (pure_chain_start _ _ _)⟩

/-- Even a positive-length registration forces the proposition it records,
    independently of how the two tables were produced. -/
theorem pure_read_both {P : Prop} (rec : pure_record K (pure_record L P)) : P :=
  pure_record_read (pure_record_read rec)

/-- Exact logical strength of existence of a two-step record. It retains
    both the original geometric input and the recorded proposition. -/
theorem pure_strength {P : Prop} :
    (∃ e K L, rf_solution Q e K L ∧ pure_record K (pure_record L P)) ↔
      Concise.ContactInput.datum Q ∧ P := by
  constructor
  · rintro ⟨e,K,L,sol,v⟩
    exact ⟨pure_iff.mpr ⟨e,K,L,sol⟩,pure_read_both v⟩
  rintro ⟨h,p⟩
  obtain ⟨e,K,L,sol⟩ := pure_solution h
  have both := (pure_chain_next (pure_chain_next (pure_chain_start K L P)).2).1
  exact ⟨e,K,L,sol,(pure_chain_iff sol both).mpr p⟩

#print axioms pure_back_axis
#print axioms pure_back_step
#print axioms pure_back_transport
#print axioms pure_back_frames
#print axioms pure_back_criterion
#print axioms pure_back_flip
#print axioms pure_back
#print axioms pure_pointed_iff
#print axioms pure_iff
#print axioms pure_self_iff
#print axioms pure_read_both
#print axioms pure_strength
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
