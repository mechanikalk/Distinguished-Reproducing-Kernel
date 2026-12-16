import ReturnGrowExample
import ReturnGeoDirectedExample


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



variable {J : X → X → Prop}
/-- Twist all columns through the same involutive paired motion.
    A contact of the unit with its image becomes a loop. The transformed
    displacement still passes the base tests, but the loop prevents
    a return for every choice of origin, unit and displacement. -/
theorem uf_negative (h : ex_joint Q e o M) (p : ge_direct_map Q J)
    (j : sc_pair Q J J) (sep : ∀ {a b}, SameRow Q a b → a=b)
    (loop : ge_direct_twist Q J e e) :
    gr_base (ge_direct_twist Q J) e o (Chain J M) ∧
    ¬ ∃ a b N, gr_return (ge_direct_twist Q J) a b N := by
  let R := ge_direct_twist Q J
  obtain ⟨g,c⟩ := ex_reconstruct h
  have t := rb_conditions g c
  have live := ex_live_e h.1 (ex_shift_of h.2.1)
  have ne := (ex_projections h).2.2.2.1
  have sym : ∀ x y, R x y → R y x := by
    rintro x y ⟨z,yz,xz⟩
    obtain ⟨w,xw⟩ := p.1 x
    exact ⟨w,xw,(j.2.2 (p.2.1 yz) xw).mp (h.1 _ _ xz)⟩
  have loc := ge_direct_local p sep t.2.2.1
  have axis := ge_preaxis loop loc (ge_prior sym ((ge_direct_org p).mpr g.2.1)
    (fun bad => bad e loop) loc)
  have zs := sx_graph h.1 g.2.1 live
  have pj := parallel_under zs.reverse (sc_link h.1 zs j).parallel
  have f := chain_parallel pj h.2.1.1
  have step : ex_shift R e o (Chain J M) := by
    refine ⟨⟨f.total,f.onto,?_⟩,⟨_,gr_dilate_zero h j,h.2.1.2.1⟩,?_⟩
    · intro k _ _ _ _ nk xu yv
      exact (ge_direct_same p).trans ((f.compare (fun z => nk ((ge_direct_org p).mpr z)) xu yv).trans (ge_direct_same p).symm)
    rintro x y ⟨u,xu,uy⟩
    rcases h.2.1.2.2.2 u y uy with ue|⟨v,rv,yv⟩
    · obtain ⟨a,ea⟩ := p.1 e
      exact .inl ⟨a,ea,(j.2.2 (p.2.1 xu) ea).mp ue⟩
    obtain ⟨a,va⟩ := p.1 v
    exact .inr ⟨a,(ge_direct_ray p).mpr ((p.2.2.2 va e).mp rv),v,p.2.1 va,yv⟩
  have turns (x : X) : ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D := by
    obtain ⟨y,D,d,xy,al,_⟩ := t.2.2.2 x
    have d' := ge_direct_turn p sep d (by
      intro a b u v ab au bv
      obtain ⟨i,k,ai,bk,ik⟩ := d.2.2.2 _ _ j a b ab
      exact p.2.2.1 ai au ▸ p.2.2.1 bk bv ▸ ik)
    exact ⟨y,D,⟨d'.1,d'.2.1,d'.2.2.1⟩,xy,(ge_direct_ali p).mpr al,ge_diag loop d'⟩
  obtain ⟨f,nf,ef⟩ := ge_quiet (fun bad => bad e loop) ne axis
  obtain ⟨y,D,d,fy,al,k⟩ := turns f
  refine ⟨⟨sym,step,axis,?_,f,y,D,nf,ef,d,fy,al,k⟩,?_⟩
  · intro x
    obtain ⟨z,A,a,xz,v,_⟩ := turns x
    exact ⟨z,A,a,xz,v⟩
  rintro ⟨_,_,_,q⟩
  obtain ⟨b,r⟩ := ex_reconstruct (gr_exact.mp q)
  exact rb_clean b r e loop

open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel
/-- Negate the second argument on the countable complex model. The
    incidence relation is symmetric and admits a strictly increasing
    sequence of observed states. The states here are not constrained
    to follow the displacement. -/
theorem uf_negative_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      gr_base Q e o M ∧ Q e e ∧
      (∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧
        ∃ y t, S (i+1) y ∧ Q y t ∧ ∀ x, S i x → ¬ Q x t) ∧
      ¬ ∃ a b N, gr_return Q a b N := by
  let C := Euclid.Complex
  let I := (Concise.ClaudeModel.Q : Pt C → Pt C → Prop)
  have st : Start I pe pf po := model_start
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  have joint : positive_joint (Entries (compactPoint (F:=Euclid.Complex))) :=
    ⟨asym,_,_,r.1.1,(positive_ladder_iff r).mpr heat⟩
  have rep : rl_round I pe po :=
    (bn_move_round (ReflectionExamples.model_frame C).2 _ _).mpr
      ((rl_history r).mpr ((script_sign_history_iff r).mpr joint))
  have g := (ir_relax.mp (sc_base_of st)).2
  have c := sc_cycle_of st rep
  obtain ⟨M,h⟩ := ex_marked.mpr ⟨g,c⟩
  have j := ge_direct_motion_sign (F:=C)
  let J := fun x y : Pt C => y=ge_direct_neg x
  have p : ge_direct_map I J :=
    ⟨fun _ => ⟨_,rfl⟩,by rintro x _ rfl; exact (ge_direct_inv x).symm,
      by rintro x _ _ rfl rfl; rfl,by
        rintro x _ rfl k
        exact ⟨ge_direct_rad,fun v => ge_direct_inv x ▸ ge_direct_rad v⟩⟩
  have loop : ge_direct_twist I J pe pe := ⟨_,rfl,(ge_direct_constants (F:=C)).1⟩
  obtain ⟨yes,no⟩ := uf_negative h p j row_inj loop
  exact ⟨_,_,_,_,_,yes,loop,ge_direct_growth p (rb_conditions g c) pe_ne,no⟩

#print axioms uf_negative
#print axioms uf_negative_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
