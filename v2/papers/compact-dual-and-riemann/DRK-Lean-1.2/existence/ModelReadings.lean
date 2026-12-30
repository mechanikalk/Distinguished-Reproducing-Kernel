import ModelReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## ReturnPointObserve -/
section
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {n g : X}
variable {B : X → X → X → X → Prop} {r q : X}

/-- The shift can be observed as a contact table on the same labels.
    A destination is a name whose incidence row is the observed row. -/
def pt_shift (Q B : X → X → Prop) (x u : X) := ∀ t, B x t ↔ Q u t

/-- Each shifted row is an incidence row and conversely. To test
    transport, use one positive destination contact in a direction
    on which the two input rows agree. -/
def pt_table (Q B : X → X → Prop) :=
  (∀ x, ∃ u, pt_shift Q B x u) ∧ (∀ u, ∃ x, pt_shift Q B x u) ∧
  ∀ {k x y t}, Radial Q k t → Same Q k x y → B x t → B y t

def pt_observe (Q : X → X → Prop) (e o f : X) (B D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_table Q B ∧ pt_shift Q B o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
  (∀ x, (∃ t, Radial Q e t ∧ B x t) ∨ Q x e ∧
    (Radial Q e x ∨ ∃ t a V, Radial Q f t ∧ B x t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
  ls_grid Q e o (pt_shift Q B) D

theorem pt_table_map {B : X → X → Prop} (b : pt_table Q B) :
    pmx_map Q (pt_shift Q B) := by
  refine ⟨b.1,b.2.1,?_⟩
  intro k x y u v _ xu yv same t rt
  have rev : Same Q k y x := fun w rw => (same w rw).symm
  exact (xu t).symm.trans ((show B x t ↔ B y t from
    ⟨b.2.2 rt same,b.2.2 rt rev⟩).trans (yv t))

theorem pt_table_restore {B : X → X → Prop} (w : pt_observe Q e o f B D) :
    ls_marked Q e o f (pt_shift Q B) D := by
  obtain ⟨sym,b,oe,q,d,fe,step,g⟩ := w
  refine ⟨sym,pt_table_map b,oe,q,d,fe,?_,g⟩
  intro x u xu
  rcases step x with ⟨t,r,xt⟩|⟨xe,rx|⟨t,a,V,r,xt,v,xa,ra⟩⟩
  · exact .inl ⟨t,r,(xu t).mp xt⟩
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,(xu t).mp xt,v,xa,ra⟩⟩

/-- The guard excluding silent directions is unnecessary. At a
    silent label, agreement on its direction is agreement everywhere. -/
theorem pt_unguarded (w : ls_marked Q e o f M D)
    (xu : M x u) (yv : M y v) (same : Same Q k x y) : Same Q k u v := by
  have base := ls_base w
  obtain ⟨zero,_,axis,_⟩ := ent_facts base
  obtain ⟨_,rot,_⟩ := rdr_geometry (cpx_read base)
  have stage : co_stage Q e o := ⟨w.1,zero,⟨M,base.2.1⟩,rot.1,axis⟩
  rcases co_split stage k with z|n
  · exact fun t _ => pmx_row w.1 w.2.1 xu yv (fun i => same i (.inr
      (fun ⟨j,kj,_⟩ => z j kj))) t
  exact w.2.1.2.2 n xu yv same

theorem pt_read (w : ls_marked Q e o f M D) (xu : M x u) :
    pt_shift Q (Chain M Q) x u := by
  intro t
  exact ⟨fun ⟨_,xv,h⟩ => (pmx_row w.1 w.2.1 xv xu (fun _ => Iff.rfl) t).mp h,
    fun h => ⟨u,xu,h⟩⟩

theorem pt_table_of (w : ls_marked Q e o f M D) :
    pt_observe Q e o f (Chain M Q) D := by
  have zero := (ent_facts (ls_base w)).1
  obtain ⟨sym,m,oe,q,d,fe,step,g⟩ := id w
  refine ⟨sym,⟨?_,?_,?_⟩,pt_read w oe,q,d,fe,?_,g.1,?_⟩
  · exact fun x => (m.1 x).imp (fun _ => pt_read w)
  · exact fun u => (m.2.1 u).imp (fun _ => pt_read w)
  · rintro k x y t rt same ⟨u,xu,ut⟩
    obtain ⟨v,yv⟩ := m.1 y
    exact ⟨v,yv,(pt_unguarded w xu yv same t rt).mp ut⟩
  · intro x
    obtain ⟨u,xu⟩ := m.1 x
    rcases step x u xu with ⟨t,r,ut⟩|⟨xe,rx|⟨t,a,V,r,ut,v,xa,ra⟩⟩
    · exact .inl ⟨t,r,u,xu,ut⟩
    · exact .inr ⟨xe,.inl rx⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,r,⟨u,xu,ut⟩,v,xa,ra⟩⟩
  intro a ra
  rcases g.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,rep⟩
  · exact .inl eq
  refine .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,?_,rep⟩
  intro ao
  obtain ⟨y,ay⟩ := m.1 a
  have yo := g.1 (zero_axis zero) (fun t => (pt_read w ay t).symm.trans (ao t))
  exact cy (yo ▸ ay)

theorem pt_observe_iff :
    Concise.ContactInput.squares Q ↔ ∃ e o B f D, pt_observe Q e o f B D := by
  apply ls_literal.trans
  exact ⟨fun ⟨e,o,M,f,D,w⟩ => ⟨e,o,_,f,D,pt_table_of w⟩,
    fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,_,f,D,pt_table_restore w⟩⟩

end

/-! ## ReturnPointConditions -/
section
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {g : X}
variable {B : X → X → X → X → Prop} {r q : X}
variable {B : X → X → Prop}

/-- The observed contacts determine the shift, whereas the positive
    cycle condition depends only on the original relation and the turn. -/
def pt_conditions (Q : X → X → Prop) (e o f : X) (B D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_table Q B ∧ pt_shift Q B o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
  (∀ x, (∃ t, Radial Q e t ∧ B x t) ∨ Q x e ∧
    (Radial Q e x ∨ ∃ t a V, Radial Q f t ∧ B x t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
  pt_grid Q e o D

theorem pt_conditions_iff : pt_conditions Q e o f B D ↔ pt_observe Q e o f B D := by
  constructor
  · rintro ⟨sym,b,oe,q,d,fe,step,g⟩
    have test : ws_step Q e f (pt_shift Q B) := by
      intro x u xu
      rcases step x with ⟨t,r,xt⟩|⟨xe,rx|⟨t,a,V,r,xt,v,xa,ra⟩⟩
      · exact .inl ⟨t,r,(xu t).mp xt⟩
      · exact .inr ⟨xe,.inl rx⟩
      exact .inr ⟨xe,.inr ⟨t,a,V,r,(xu t).mp xt,v,xa,ra⟩⟩
    have base := wa_stage sym (pt_table_map b) oe (pt_grid_axis g) q d fe test
    exact ⟨sym,b,oe,q,d,fe,step,(pt_grid_equiv base).mp g⟩
  intro w
  have base := ls_base (pt_table_restore w)
  obtain ⟨sym,b,oe,q,d,fe,step,g⟩ := w
  exact ⟨sym,b,oe,q,d,fe,step,(pt_grid_equiv base).mpr g⟩

theorem pt_squares :
    Concise.ContactInput.squares Q ↔ ∃ e o B f D, pt_conditions Q e o f B D := by
  apply pt_observe_iff.trans
  exact ⟨fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,pt_conditions_iff.mpr w⟩,
    fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,pt_conditions_iff.mp w⟩⟩

/-- The measured table is recovered on every original pair of names. -/
theorem pt_readback (w : pt_conditions Q e o f B D) :
    ls_marked Q e o f (pt_shift Q B) D ∧
      Equivalent B (Chain (pt_shift Q B) Q) := by
  refine ⟨pt_table_restore (pt_conditions_iff.mp w),?_⟩
  intro x t
  obtain ⟨u,xu⟩ := w.2.1.1 x
  exact ⟨fun h => ⟨u,xu,(xu t).mp h⟩,fun ⟨_,xv,vt⟩ => (xv t).mpr vt⟩

end

/-! ## ReturnOneLiteral -/
section
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Radial)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b d h i j l m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {B P V : X → X → Prop}
variable {L : X → X → X → Prop}

def op_observed (Q : X → X → Prop) (e o f : X) (B D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_table Q B ∧ pt_shift Q B o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
  (∀ x, (∃ t, Radial Q e t ∧ B x t) ∨ Q x e ∧
    (Radial Q e x ∨ ∃ t a V, Radial Q f t ∧ B x t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
  ∃ P, op_grid Q e o D P

theorem op_observe : op_observed Q e o f B D ↔ pt_conditions Q e o f B D := by
  constructor
  · rintro ⟨sym,b,oe,q,d,fe,step,g⟩
    have test : ws_step Q e f (pt_shift Q B) := by
      intro x u xu
      rcases step x with ⟨t,r,xt⟩|⟨xe,rx|⟨t,a,V,r,xt,v,xa,ra⟩⟩
      · exact .inl ⟨t,r,(xu t).mp xt⟩
      · exact .inr ⟨xe,.inl rx⟩
      exact .inr ⟨xe,.inr ⟨t,a,V,r,(xu t).mp xt,v,xa,ra⟩⟩
    have w := op_fixed.mpr ⟨sym,pt_table_map b,oe,q,d,fe,test,g⟩
    exact ⟨sym,b,oe,q,d,fe,step,(pt_marked_grid.mp w).2.2.2.2.2.2.2⟩
  intro h
  have w := (pt_readback h).1
  obtain ⟨sym,b,oe,q,d,fe,s,_⟩ := h
  exact ⟨sym,b,oe,q,d,fe,s,(op_fixed.mp w).2.2.2.2.2.2.2⟩

/-- The only unpacking beyond definitional equality is the Bridge
    record for the transverse turn and for individual displacements. -/
theorem op_literal :
    Concise.ContactInput.phase Q ↔ ∃ e o M f D, op_observed Q e o f M D := by
  constructor
  · rintro ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,split,g⟩
    refine ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,?_,g⟩
    intro x
    rcases split x with hit|⟨xe,rx|⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
    · exact .inl hit
    · exact .inr ⟨xe,.inl rx⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
  rintro ⟨e,o,M,f,D,sym,m,oe,q,d,fe,split,g⟩
  refine ⟨e,o,M,f,D,sym,m,oe,q,⟨d.left,d.right,fun a b => d.edge a b⟩,fe,?_,g⟩
  intro x
  rcases split x with hit|⟨xe,rx|⟨t,a,V,r,s,b,v,w⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨b.left,b.right,fun i j => b.edge i j⟩,v,w⟩⟩

theorem op_equivalent : Concise.ContactInput.phase Q ↔ Concise.ContactInput.squares Q := by
  apply op_literal.trans
  apply Iff.trans _ pt_squares.symm
  exact ⟨fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,op_observe.mp w⟩,
    fun ⟨e,o,B,f,D,w⟩ => ⟨e,o,B,f,D,op_observe.mpr w⟩⟩

theorem op_prior : Concise.ContactInput.phase Q ↔ Concise.ContactInput.datum Q :=
  op_equivalent.trans ls_equivalent

theorem op_solution : Concise.ContactInput.phase Q ↔ ∃ e K L, rf_solution Q e K L :=
  op_equivalent.trans ls_solution

end

/-! ## ReturnRowBase -/
section
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Radial)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b d h i j k m x w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T V : X → X → Prop}
variable {L : X → X → X → Prop}

theorem rw_exact (dist : DistinctAxis Q e) (h : Aligned Q e a) : Radial Q e a := by
  obtain ⟨t,r,w⟩ := h
  exact (dist r (fun k => (w k).symm)).symm ▸ r

theorem rw_weaken (s : ws_step Q e f M) : rw_step Q e f M := by
  intro x u xu
  rcases s _ _ xu with hit|⟨xe,r|⟨t,a,V,r,ut,d,xa,ra⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl (rw_align r)⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,ut,d,xa,rw_align ra⟩⟩

theorem rw_strengthen (dist : DistinctAxis Q e) (s : rw_step Q e f M) : ws_step Q e f M := by
  intro x u xu
  rcases s _ _ xu with hit|⟨xe,r|⟨t,a,V,r,ut,d,xa,ra⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl (rw_exact dist r)⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,ut,d,xa,rw_exact dist ra⟩⟩

theorem rw_of (w : ls_marked Q e o f M D) (phase : op_phase Q e P) :
    rw_marked Q e o f M D P := by
  have base := ls_base w
  have dist : DistinctAxis Q e := w.2.2.2.2.2.2.2.1
  obtain ⟨_,⟨T,i,j,p,ei,je,ne⟩,g⟩ := op_build w phase
  have ri := (ls_image base ((cpx_pairs base).1 _ _ p) ei).1
  obtain ⟨sym,m,oe,q,d,fe,s,_⟩ := w
  refine ⟨sym,m,oe,q,d,fe,rw_weaken s,⟨_,_,_,p,ei,je,
    fun row => ne (ent_row_pin base ri row).symm⟩,?_⟩
  intro a ra
  rcases g a (rw_exact dist ra) with rfl|t
  · exact .inl (fun _ => Iff.rfl)
  exact .inr t

theorem rw_base (w : rw_marked Q e o f M D P) (dist : DistinctAxis Q e) :
    cpx_base Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,s,_,g⟩ := w
  apply wa_stage sym m oe _ q d fe (rw_strengthen dist s)
  refine ⟨dist,?_⟩
  intro a ra
  rcases g a (rw_align ra) with row|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_⟩
  · exact .inl (dist ra (fun t => (row t).symm)).symm
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩

theorem rw_restore (w : rw_marked Q e o f M D P) (dist : DistinctAxis Q e) :
    ls_marked Q e o f M D := by
  have b := rw_base w dist
  obtain ⟨sym,m,oe,q,d,fe,s,⟨T,i,j,p,ei,je,ne⟩,g⟩ := w
  have phase : op_phase Q e P :=
    ⟨T,i,j,p,ei,je,fun eq => ne (eq ▸ (show SameRow Q i i from fun _ => Iff.rfl))⟩
  have split : ∀ a, Radial Q e a → a=o ∨
      ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
        (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a :=
    fun a ra => (g a (rw_align ra)).imp (fun row => (dist ra (fun t => (row t).symm)).symm) id
  have part : ls_partial Q e o f M D := by
    refine ⟨sym,m,oe,q,d,fe,rw_strengthen dist s,dist,?_⟩
    intro a ra
    rcases split a ra with eq|⟨H,J,k,u,v,h,r,t,eu,kv,uv,cy,_⟩
    · exact .inl eq
    exact .inr ⟨H,J,k,u,v,h,r,t,eu,kv,uv,fun ao => cy ((pt_incoming b a).mp ao).2⟩
  apply ((op_independent part).2 P phase).mpr
  intro a ra
  rcases split a ra with eq|⟨H,J,k,u,v,h,r,t,_,_,_,_,path⟩
  · exact .inl eq
  exact .inr ⟨_,_,pmv_join h h,⟨k,r,t⟩,path⟩

theorem rw_fixed : ls_marked Q e o f M D ↔ DistinctAxis Q e ∧ ∃ P, rw_marked Q e o f M D P := by
  constructor
  · intro w
    obtain ⟨P,ph⟩ := (op_independent (ls_forget w)).1
    exact ⟨w.2.2.2.2.2.2.2.1,P,rw_of w ph⟩
  exact fun ⟨d,_,h⟩ => rw_restore h d

theorem rw_pointed :
    (∃ K L, rf_solution Q e K L) ↔ rw_at Q e ∧ DistinctAxis Q e := by
  apply ls_pointed.symm.trans
  constructor
  · rintro ⟨o,M,f,D,w⟩
    obtain ⟨s,P,r⟩ := rw_fixed.mp w
    exact ⟨⟨o,f,M,D,P,r⟩,s⟩
  exact fun ⟨⟨o,f,M,D,P,r⟩,s⟩ => ⟨o,M,f,D,rw_restore r s⟩

end

/-! ## ReturnRowLiteral -/
section
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign

theorem rw_comparison : Concise.ContactInput.phase Q ↔ ∃ e, rw_at Q e ∧ DistinctAxis Q e :=
  op_solution.trans (exists_congr fun _ => rw_pointed)

end

/-! ## Selection -/
section
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s : X}
variable {K L : X → X → X → Prop}

/-- The mark is existential. The two tests on its axis are recovered
    simultaneously. A bare row solution can have duplicate axial names. -/
theorem hs_exact_criterion :
    Concise.ContactInput.datum Q ↔ ∃ e K L, rax_solution Q e K L ∧ DistinctAxis Q e := by
  constructor
  · intro h
    obtain ⟨e,⟨o,f,M,D,P,w⟩,dist⟩ := rw_comparison.mp (op_prior.mpr h)
    obtain ⟨K,L,obs⟩ := rax_exists w
    exact ⟨e,K,L,rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,obs⟩,dist⟩
  rintro ⟨e,K,L,s,dist⟩
  exact op_prior.mp (rw_comparison.mpr ⟨e,(rax_recover.mp s).1,dist⟩)

end

end

/-! ## Witness -/
section
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial)

section
open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]
variable {x y k : Pt F} {H G : Pt F → Pt F → Prop}

/-- On the compact field plane each row has just one name. -/
theorem hs_model_radial (al : Aligned ClaudeModel.Q k x) : Radial ClaudeModel.Q k x := by
  obtain ⟨t,kt,tx⟩ := al
  exact row_inj tx ▸ kt

/-- The inverse of the model's perpendicular map sends pf to pe.
    It is available even for the identity involution. -/
theorem hs_model_perpendicular (F : Type) [Fld F] :
    ∃ R, hs_perp_motion (ClaudeModel.Q : Pt F → Pt F → Prop) R ∧ R pf pe ∧
      R (perp pf) pf := by
  let R := fun x u : Pt F => x = perp u
  have fe : R pf pe := pair_eq (by fring [pf,perp,pe]) (by fring [pf,perp,pe])
  refine ⟨R,⟨⟨?_,fun y => ⟨perp y,rfl⟩,?_⟩,?_⟩,fe,rfl⟩
  · intro x
    exact ⟨(x.2†,-(x.1†)),pair_eq (by fring [perp]) (by fring [perp])⟩
  · intro x y u v xu yv
    change x = perp u at xu
    change y = perp v at yv
    cases xu
    cases yv
    have eq : h (perp u) (perp v) = h v u := by fring [h,perp]
    exact ⟨fun q => Q_symm (show ClaudeModel.Q v u from eq.symm.trans q),
      fun q => eq.trans (Q_symm q)⟩
  intro x u xu y yx hit
  change x = perp u at xu
  cases xu
  have dy := radial_det (hs_model_radial (total_aligned_flip yx))
  have val : h y u = -(det (perp u) y) := by fring [h,det,perp]
  have zero : h y u = 𝟘 := val.trans ((congrArg Neg.neg dy).trans Fld.neg_zero)
  exact neg_one_ne_zero ((show h y u = -𝟙 from hit).symm.trans zero)

theorem hs_model_cover (x : Pt F) :
    (∃ t, Radial ClaudeModel.Q pf t ∧ ClaudeModel.Q x t) ∨ Aligned ClaudeModel.Q pe x := by
  rcases Fld.dec x.2 𝟘 with zero|live
  · exact .inr (rw_align ((FieldModel.model_axis_iff x).mpr ⟨x.1,pair_eq rfl zero⟩))
  have nz : h x pf ≠ 𝟘 := fun eq => live ((h_pf x).symm.trans eq)
  obtain ⟨j,hj⟩ : ∃ j, h x pf * j = 𝟙 := ⟨_,mulI nz⟩
  have eval : h x (sm ((-j)†) pf) = -(h x pf * j) :=
    (h_sm_right _ _ _).trans (by fring)
  exact .inl ⟨_,ClaudeModel.radial_sm _ pf,eval.trans (congrArg Neg.neg hj)⟩

/-- Every model field gives all the frame clauses except the separately
    stated closure test. Neither choice of involution is presumed here. -/
theorem hs_model_base (F : Type) [Fld F] :
    ∃ R N, hs_frame_base (ClaudeModel.Q : Pt F → Pt F → Prop) pe po pf R N := by
  obtain ⟨R,rot,fe,zf⟩ := hs_model_perpendicular F
  obtain ⟨N,slide,oe⟩ := model_slide (F := F)
  obtain ⟨n,no⟩ := slide.toParallel.onto po
  have sym : ∀ x y : Pt F, ClaudeModel.Q x y → ClaudeModel.Q y x := fun _ _ => Q_symm
  have zero : Origin ClaudeModel.Q (po : Pt F) := not_Q_po
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ze : ClaudeModel.Q (perp (pf : Pt F)) pe := (h_pe _).trans (by fring [perp,pf])
  refine ⟨R,N,sym,zero,.inr ⟨n,no,(zn pe).mp ze⟩,rot,fe,slide,oe,hs_model_cover,?_⟩
  intro x _
  obtain ⟨V,a,g,xa,ra,_⟩ := model_orbits x
  exact ⟨a,V,g,xa,rw_align ra⟩

/-- An arbitrary paired action on this model is forced to be a scalar
    action. This uses parallel comparison and the blank row alone. -/
theorem hs_model_scalar (p : sc_pair ClaudeModel.Q H G) :
    ∃ c : F, ∀ x y, H x y → y = sm c x := by
  have sym : ∀ x y : Pt F, ClaudeModel.Q x y → ClaudeModel.Q y x := fun _ _ => Q_symm
  have zero : Origin ClaudeModel.Q (po : Pt F) := not_Q_po
  have ne : ¬ Origin ClaudeModel.Q (pe : Pt F) := not_origin.mpr pe_ne
  have s := sx_graph sym zero ne
  have m := parallel_under s.reverse (sc_link sym s p).parallel
  obtain ⟨u,ou⟩ := p.1.1 po
  have eq : u = po := origin_iff'.mp ((sc_origin p ou).mp zero)
  exact par_scal m (show H po po from eq ▸ ou)

end

section
open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]
variable {x y k : Pt F} {H G : Pt F → Pt F → Prop}

theorem hs_model_line (c : F) (al : Aligned ClaudeModel.Q k x) :
    Aligned ClaudeModel.Q k (sm c x) := by
  rcases decP k po with blank|live
  · cases blank
    exact rw_align (.inr (fun ⟨t,pt,_⟩ => not_Q_po t pt))
  obtain ⟨d,dx⟩ := dep live (radial_det (hs_model_radial al))
  cases dx
  have eq : sm (c*d) k = sm c (sm d k) := pair_eq (mulA _ _ _) (mulA _ _ _)
  exact eq ▸ rw_align (ClaudeModel.radial_sm (c*d) k)

theorem hs_model_motion {c : F} (nz : c ≠ 𝟘) :
    LineMotion ClaudeModel.Q (fun x y : Pt F => y = sm c x) := by
  have p := scale_parallel nz
  refine ⟨p.total,p.onto,?_⟩
  intro x y xy k
  cases xy
  refine ⟨hs_model_line c,?_⟩
  intro al
  have eq : sm (Fld.inv c) (sm c x) = x :=
    pair_eq (inv_cancel (mulI nz) x.1) (inv_cancel (mulI nz) x.2)
  exact eq ▸ hs_model_line (Fld.inv c) al

/-- Both legs are determined by one nonzero multiplier. -/
theorem hs_model_scale_pair {c : F} (nz : c ≠ 𝟘) :
    sc_pair ClaudeModel.Q (fun x y : Pt F => y = sm c x)
      (fun x y : Pt F => y = sm (Fld.inv c)† x) := by
  have live : Fld.inv c ≠ 𝟘 := by
    intro z
    have eq := congrArg (fun b => c * b) z
    exact Fld.one_ne_zero ((mulI nz).symm.trans (eq.trans (Fld.mul_zero c)))
  refine ⟨hs_model_motion nz,hs_model_motion (cj_ne live),?_⟩
  intro x y u v xu yv
  cases xu
  cases yv
  have read : h (sm c x) (sm (Fld.inv c)† y) = h x y := by
    have step : (Fld.inv c)†† * h (sm c x) y = Fld.inv c * (c * h x y) :=
      (congrArg (fun m => m * h (sm c x) y) (cjJ (Fld.inv c))).trans
        (congrArg (fun m => Fld.inv c * m) (h_sm_left c x y))
    exact (h_sm_right _ _ _).trans (step.trans (inv_cancel (mulI nz) _))
  exact ⟨fun hit => read.trans hit,fun hit => read.symm.trans hit⟩

/-- A nonzero vector detects a multiplier by one inner product. -/
theorem hs_model_injective {a b : F} (nx : x ≠ po) (eq : sm a x = sm b x) : a = b := by
  have step : a * h x x = b * h x x :=
    (h_sm_left a x x).symm.trans ((congrArg (fun t => h t x) eq).trans (h_sm_left b x x))
  exact ClaudeModel.mul_cancel (ClaudeModel.norm_ne nx)
    ((mulC _ _).trans (step.trans (mulC _ _)))

/-- Detect a square at any nonzero mark, without identifying its
    coordinates or choosing a basis through it. -/
theorem hs_model_squares_at (nx : ¬ Origin ClaudeModel.Q x)
    (roots : ∀ y, Aligned ClaudeModel.Q x y → Origin ClaudeModel.Q y ∨
      ∃ H G i, sc_pair ClaudeModel.Q H G ∧ H x i ∧ H i y) :
    ∀ a : F, ∃ b : F, b*b = a := by
  intro a
  have live := not_origin.mp nx
  rcases roots _ (rw_align (ClaudeModel.radial_sm a x)) with blank|⟨H,G,i,p,xi,ia⟩
  · have zero : sm ((𝟘 : F)*𝟘) x = po := pair_eq (by fring [sm,po]) (by fring [sm,po])
    exact ⟨𝟘,hs_model_injective live (zero.trans (origin_iff'.mp blank).symm)⟩
  obtain ⟨c,m⟩ := hs_model_scalar p
  have eq : sm (c*c) x = sm c (sm c x) := pair_eq (mulA _ _ _) (mulA _ _ _)
  exact ⟨c,hs_model_injective live
    (eq.trans ((congrArg (sm c) (m _ _ xi)).symm.trans (m _ _ ia).symm))⟩

/-- On the comparison models, crossing closure is exactly
    surjectivity of the square map, including zero. -/
theorem hs_model_closure (F : Type) [Fld F] :
    hs_axis_closure (ClaudeModel.Q : Pt F → Pt F → Prop) pe ↔
      ∀ a : F, ∃ b : F, b*b = a := by
  obtain ⟨R,N,sym,zero,_,rot,fe,slide,oe,_,_⟩ := hs_model_base F
  have ne : ¬ Origin ClaudeModel.Q (pe : Pt F) := not_origin.mpr pe_ne
  have nf : ¬ Origin ClaudeModel.Q (pf : Pt F) := not_origin.mpr pf_ne
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  constructor
  · intro closed
    exact hs_model_squares_at ne (hs_closure_roots sym rot fe zero slide oe off ne closed)
  intro squares
  apply hs_roots_close sym
  intro x ex
  obtain ⟨a,xa⟩ := (FieldModel.model_axis_iff x).mp (hs_model_radial ex)
  cases xa
  obtain ⟨b,sq⟩ := squares a
  cases sq
  rcases Fld.dec b 𝟘 with z|nz
  · cases z
    exact .inl (origin_iff'.mpr (pair_eq (by fring [po]) rfl))
  exact .inr ⟨_,_,sm b pe,hs_model_scale_pair nz,rfl,
    pair_eq (by fring [sm,pe]) (by fring [sm,pe])⟩

end

section
open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]
variable {y : Pt F}

/-- A real scalar has a square root in the complexification precisely
    when it or its negative has a square root on the fixed line. -/
theorem hs_real_square_iff (a : F) :
    (∃ b : Cplx F, Cplx.times b b = Cplx.ofReal a) ↔
      (∃ r : F, r*r = a) ∨ (∃ s : F, s*s = -a) := by
  constructor
  · rintro ⟨⟨r,s⟩,sq⟩
    have re : r*r + -(s*s) = a := congrArg Cplx.re sq
    have im : r*s + s*r = 𝟘 := congrArg Cplx.im sq
    rcases Fld.dec r 𝟘 with rz|rn
    · cases rz
      have eq : -(s*s) = a := (show -(s*s) = 𝟘*𝟘 + -(s*s) by fring).trans re
      exact .inr ⟨s,(show s*s = - -(s*s) by fring).trans (congrArg Neg.neg eq)⟩
    rcases Fld.dec s 𝟘 with sz|sn
    · cases sz
      exact .inl ⟨r,(show r*r = r*r + -(𝟘*𝟘) by fring).trans re⟩
    have two : (𝟙 : F) + 𝟙 ≠ 𝟘 := fun z => one_ne_neg_one (Fld.neg_unique z)
    exact (ClaudeModel.mul_ne two (ClaudeModel.mul_ne rn sn)
      ((show (𝟙+𝟙)*(r*s) = r*s + s*r by fring).trans im)).elim
  rintro (⟨r,rr⟩|⟨s,ss⟩)
  · refine ⟨⟨r,𝟘⟩,Cplx.ext ?_ ?_⟩
    · change r*r + -(𝟘*𝟘) = a
      exact (show r*r + -(𝟘*𝟘) = r*r by fring).trans rr
    change r*𝟘 + 𝟘*r = 𝟘
    fring
  refine ⟨⟨𝟘,s⟩,Cplx.ext ?_ ?_⟩
  · change 𝟘*𝟘 + -(s*s) = a
    exact (congrArg (fun t : F => 𝟘*𝟘 + -t) ss).trans (by fring)
  change 𝟘*s + s*𝟘 = 𝟘
  fring

/-- Squaring the translated point removes the unknown direction.
    The multiplier on the right belongs to the fixed line. -/
theorem hs_translate_square (z : Cplx F) {t : F} (tt : t*t = Cplx.norm z) :
    let u := Cplx.plus z (Cplx.ofReal t)
    Cplx.times u u = Cplx.times (Cplx.ofReal ((z.re+z.re)+(t+t))) z := by
  intro u
  apply Cplx.ext
  · change (z.re+t)*(z.re+t) + -((z.im+𝟘)*(z.im+𝟘)) =
      ((z.re+z.re)+(t+t))*z.re + -(𝟘*z.im)
    have eq : t*t = z.re*z.re + z.im*z.im := tt
    exact (show (z.re+t)*(z.re+t) + -((z.im+𝟘)*(z.im+𝟘)) =
      t*t + ((z.re*z.re + (t+t)*z.re) + -(z.im*z.im)) by fring).trans
      ((congrArg (fun q => q + ((z.re*z.re + (t+t)*z.re) + -(z.im*z.im))) eq).trans
        (by fring))
  change (z.re+t)*(z.im+𝟘) + (z.im+𝟘)*(z.re+t) =
    ((z.re+z.re)+(t+t))*z.im + 𝟘*z.re
  fring

theorem hs_divide_square {w c z : F} (live : w ≠ 𝟘) (eq : w*w = (c*c)*z) :
    ∃ y : F, y*y = z := by
  have nc : c ≠ 𝟘 := by
    intro blank
    cases blank
    exact ClaudeModel.mul_ne live live (eq.trans (by fring))
  refine ⟨w * Fld.inv c,?_⟩
  have idc : Fld.inv c * c = 𝟙 := (mulC _ _).trans (mulI nc)
  exact (show w*Fld.inv c * (w*Fld.inv c) = (w*w)*(Fld.inv c * Fld.inv c) by fring).trans
    ((congrArg (fun m => m*(Fld.inv c * Fld.inv c)) eq).trans
      ((show c*c*z*(Fld.inv c * Fld.inv c) =
          ((Fld.inv c*c)*(Fld.inv c*c))*z by fring).trans
        ((congrArg (fun m => m*m*z) idc).trans (by fring))))

/-- Construct roots without a pre-existing chart or return. When the
    translated point vanishes the original scalar was already real. -/
theorem hs_complex_squares (fixed : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ r : F, r*r = a) ∨ (∃ s : F, s*s = -a)) :
    letI := Cplx.field fixed
    ∀ z : Cplx F, ∃ w : Cplx F, w*w = z := by
  letI := Cplx.field fixed
  intro z
  obtain ⟨t,tt⟩ := Cplx.norm_as_square fixed z
  rcases Fld.dec (z + Cplx.ofReal t) 𝟘 with blank|live
  · have neg : z = -Cplx.ofReal t := Fld.neg_unique ((addC _ _).trans blank)
    have real : Cplx.ofReal (-t) = -Cplx.ofReal t := Cplx.ext rfl Fld.neg_zero.symm
    obtain ⟨w,ww⟩ := (hs_real_square_iff (-t)).mpr (sign _)
    exact ⟨w,ww.trans (real.trans neg.symm)⟩
  obtain ⟨c,cc⟩ := (hs_real_square_iff ((z.re+z.re)+(t+t))).mpr (sign _)
  exact hs_divide_square (c := c) live ((hs_translate_square z tt).trans
    (congrArg (fun v => Cplx.times v z) cc.symm))

/-- A closed positive instance on the constructed ordered line. -/
theorem hs_constructed_closure :
    hs_axis_closure (ClaudeModel.Q : Pt FieldModel.Euclid.Complex →
      Pt FieldModel.Euclid.Complex → Prop) pe :=
  (hs_model_closure FieldModel.Euclid.Complex).mpr
    (hs_complex_squares FieldModel.Euclid.stable FieldModel.Euclid.total)

end

end

/-! ## Construction -/
section
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-- The constructed complexification provides a frame and a closed scalar
    axis. Obtain a solution directly from these two facts. No geometric
    report or prior existence of the recorded statement is required. -/
theorem hs_separated_entry :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      rax_solution R i U V ∧ (∀ x y, SameRow R x y → x=y) := by
  obtain ⟨R,N,base⟩ := hs_model_base FieldModel.Euclid.Complex
  obtain ⟨U,V,s⟩ := hs_frame_support.mp
    ⟨ClaudeModel.po,ClaudeModel.pf,R,N,base,hs_constructed_closure⟩
  exact ⟨ClaudeModel.Pt FieldModel.Euclid.Complex,ClaudeModel.Q,ClaudeModel.pe,
    U,V,s,fun _ _ row => ClaudeModel.row_inj row⟩

theorem hs_direct_entry :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      rax_solution R i U V ∧ DistinctAxis R i := by
  obtain ⟨Y,R,i,U,V,s,sep⟩ := hs_separated_entry
  exact ⟨Y,R,i,U,V,s,fun {_ _} _ row => sep _ _ row⟩

/-- Return to the original sentence before importing either extension. -/
theorem hs_direct_datum :
    ∃ (Y : Type) (R : Y → Y → Prop), Concise.ContactInput.datum R := by
  obtain ⟨Y,R,i,U,V,s,pin⟩ := hs_direct_entry
  exact ⟨Y,R,hs_exact_criterion.mpr ⟨i,U,V,s,pin⟩⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHAxisReadContacts -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o d i j k s t u v x z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- The equation alone is equivalent to reconstruction of the
    table from its selected solutions, contact by contact. The
    converse only calls a solution when given an actual contact. -/
theorem axisread_contacts :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    ∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t := by
  constructor
  · intro h k t
    constructor
    · intro kt
      obtain ⟨e,K,L,ee,s⟩ := axisread_criterion.mpr ⟨⟨k,t,kt⟩,h⟩
      have sol := (incidence_equation s).1
      exact ⟨e,ee,sol,(unitrow_readback sol ee k t).mp kt⟩
    rintro ⟨_,ee,s,link⟩
    exact (unitrow_readback s ee k t).mpr link
  intro recov x k t
  constructor
  · intro kt
    obtain ⟨e,ee,s,_⟩ := (recov k t).mp kt
    exact ((axisread_criterion.mp ⟨e,_,_,ee,s⟩).2 x k t).mp kt
  intro answer
  have kept := answer
  obtain ⟨_,_,z,_,_,_,tz,_⟩ := answer
  obtain ⟨e,ee,s,_⟩ := (recov t z).mp tz
  exact ((axisread_criterion.mp ⟨e,_,_,ee,s⟩).2 x k t).mpr kept

end

/-! ## RHAxisReadRestore -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a d i j k p r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A T H G : X → X → Prop}

/-- Starting with either single output F, read back the normalized
    relation and the entire unit row. Quantifying over the constant
    rows of F then recovers both graphs, with no chosen mark. -/
theorem axisread_restore (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u)) := by
  intro F side T
  have pair : rax_solution (Links F) e K L :=
    side.elim (fun h => h.symm ▸ (hs_both_inputs s).1) (fun h => h.symm ▸ (hs_both_inputs s).2)
  obtain ⟨loop,sol⟩ := axisread_level pair
  have levels : Equivalent Q T := fun x y =>
    (unitrow_readback s ee x y).trans (unitrow_readback sol loop x y).symm
  have unit (i : X) : (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i := by
    rcases side with h|h
    · rw [h]
      exact (hs_common_unit s).1
    rw [h]
    exact (hs_common_unit s).2
  have run (i : X) (r : X) (hit : ∀ t, F r t i) : rax_solution T i K L :=
    hs_rebase_solution sol (fun t =>
      (levels e t).symm.trans (((unit i).mp ⟨r,hit⟩ t).trans (levels i t)))
  obtain ⟨r,hit⟩ := (unit e).mpr am_refl
  refine ⟨levels,unit,?_,?_,(axisread_criterion.mp ⟨e,K,L,loop,sol⟩).2⟩
  · intro x y z
    exact ⟨fun out => ⟨e,r,hit,((incidence_equation sol).2.2.1 x y z).mp out⟩,
      fun ⟨i,a,h,p⟩ => ((incidence_equation (run i a h)).2.2.1 x y z).mpr p⟩
  intro x y z
  exact ⟨fun out => ⟨e,r,hit,((incidence_equation sol).2.2.2 x y z).mp out⟩,
    fun ⟨i,a,h,p⟩ => ((incidence_equation (run i a h)).2.2.2 x y z).mpr p⟩

end

/-! ## RHBareRead -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f b d n x y : X}
variable {A : X → X → Prop}

/-- The opposite column is read using the blank and addition of
    the decoded relation itself. It uses no extra operation on Q. -/
theorem bare_opposite (w : rw_marked Q e o f M D P) (d : Equivalent Q A) :
    Equivalent (po_flip Q o)
      (fun x y => ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n) := by
  intro x y
  constructor
  · rintro ⟨n,yn,xn⟩
    exact ⟨o,n,(d.origin o).mp (ra_origin w),(d.sum y n o).mp yn,(d x n).mp xn⟩
  rintro ⟨b,n,blank,yn,xn⟩
  have bo := (am_is_zero w).mp ((d.origin b).mpr blank)
  exact ⟨n,(ag_rows w am_refl am_refl bo).mp ((d.sum y n b).mpr yn),(d x n).mpr xn⟩

end

/-! ## RHChartDomain -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d x z : X}

/-- For the negative face a positive lift cannot land at infinity. -/
theorem ball_lift_live (w : rw_marked Q e o f M D P)
    (form : hs_pair Q e o false a x a x d) (pd : ro_positive Q e o d) :
    ¬ SameRow Q a o := by
  intro z
  obtain ⟨_,_,_,_,_,ac,xx,neg,total⟩ := form
  have eq := (rc_add_zero w ((am_zero w ac).mpr (.inl z))).mp (an_swap w total)
  have neg' := (ag_rows w am_refl eq am_refl).mp neg
  exact pd.2 (ro_proper w (ro_diag w xx) pd.1 neg').2

end

/-! ## RHContactUnique -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c i j m n q r t u v x y z : X}
variable {g h : X}
variable {V R N : X → X → Prop}

/-- Compare a forward change with a reversible one by following
    the latter backwards. Only the blank and the two hits need
    to be identified in advance. -/
theorem contact_compare (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) (n : Slide Q f N) (ne : N o e)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨a,au⟩ := n.toParallel.onto u
  have rev := parallel_reverse n.toParallel
  have back : ∀ {x y}, N y x → Same Q f x y :=
    fun h t ft => (n.along h t ft).symm
  have xa := contact_cancel sym loop zero rot fe run cover turn
    m.1 rev.total m.2.1 (fun nk h g => (rev.compare nk h g).mp) m.2.2 back oe ne mx au
  exact pmx_row sym (pmx_of n.toParallel) au nx (am_rev xa)

/-- Before addition is available, two admissible forward changes
    already agree on every output row. -/
theorem contact_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (n : ContactForward Q f N) (fz : N f z) (ze : Q z e)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨i,oi⟩ := m.1 o
  obtain ⟨j,oj⟩ := n.1 o
  have me : ∃ r, M o r ∧ SameRow Q r e :=
    ⟨i,oi,contact_land sym loop zero rot fe both m fy ye oi⟩
  have ne : ∃ r, N o r ∧ SameRow Q r e :=
    ⟨j,oj,contact_land sym loop zero rot fe both n fz ze oj⟩
  have slide := contact_reverse sym loop zero rot fe run cover turn (contact_saturate n) ne
  exact contact_compare sym loop zero rot fe run cover turn (contact_saturate m) me
    slide ⟨e,ne,am_refl⟩ ⟨u,mx,am_refl⟩ ⟨v,⟨v,nx,am_refl⟩,am_refl⟩

/-- The canonical action is adding the unit. This identifies every
    allowed change, including those using a different perpendicular
    transport or different names of the output rows. -/
theorem contact_translate (h : DirectionTests Q e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (x u : X) :
    (∃ v, M x v ∧ SameRow Q v u) ↔ IntrinsicSum Q e x u := by
  have loop := h.2.1
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart h
  have g := an_group w
  have probe := g.reversible.toProbeSum
  have zero := ra_origin w
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have eo : Same Q f e o := fun t ft =>
    ⟨fun q => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (w.1 _ _ q)).elim,
      fun q => (zero t q).elim⟩
  have add : ContactForward Q f (IntrinsicSum Q e) :=
    ⟨probe.total e,fun nk a b sm => probe.compatible nk (fun _ _ => Iff.rfl) sm a b,
      fun {_ _} a => probe.compatible nf (fun t ft => (eo t ft).symm)
        (fun _ _ => Iff.rfl) (probe.zero zero _).1 a⟩
  obtain ⟨c,ec⟩ := probe.total e f
  have ce := ((contact_corner w.1 loop zero rot fe probe ec).1 e (.inl rfl)).mpr loop
  have same {v z} (mv : M x v) (ez : IntrinsicSum Q e x z) :=
    contact_unique w.1 loop zero rot fe h.2.2.1 (hs_frame_cover w rot fe)
      (fun a _ => rs_turns w zero a) (contact_joint w loop rot fe) m fy ye add ec ce mv ez
  constructor
  · rintro ⟨v,mv,vu⟩
    obtain ⟨z,ez⟩ := probe.total e x
    exact (ag_rows w am_refl am_refl (am_trans (am_rev (same mv ez)) vu)).mp ez
  intro eu
  obtain ⟨v,mv⟩ := m.1 x
  exact ⟨v,mv,same mv eu⟩

end

/-! ## RHIndexMatrix -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o i j u v : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X}

/-- The Hermitian condition concerns entries, before any action on vectors. -/
def HermitianEntries (Q : X → X → Prop) (e o : X) {ι : Type} (I : ι → Prop) (N : ι → ι → X) :=
  ∀ i j, I i → I j → am_star Q e o (N i j) (N j i)

/-- Row sums of the matrix-vector product over the enumerated indices. -/
def IndexAction (Q : X → X → Prop) (e o : X) {ι : Type} (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) (N : ι → ι → X) (u v : ι → X) :=
  ∀ i, I i → H (fun j => am_mul Q e o (u j) (N i j)) (v i)

end

/-! ## RHIndexSum -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j r s u x y : X}
variable {h : X}
variable {C F : X × X}
variable {S : (X × X) → (X × X) → Prop}
variable {ι : Type} {I : ι → Prop}
variable {H : (ι → X → Prop) → X → Prop}
variable {u' v' : ι → X → Prop}

/-- Insert an index and add its entry on the recovered axis. -/
def SumNext (Q : X → X → Prop) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (i : ι) (u : ι → X → Prop) (x : X) :=
  ∃ a b, H u a ∧ u i b ∧ IntrinsicSum Q a b x

/-- An enumeration without repetition carries its own summation rule.
    Empty packets and arbitrary index types are allowed. -/
def IndexSum (Q : X → X → Prop) (o : X) {ι : Type} (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) :=
  ∀ C : (ι → Prop) → ((ι → X → Prop) → X → Prop) → Prop,
    C (fun _ => False) (fun _ x => x = o) →
    (∀ S F i, C S F → ¬ S i → C (fun j => S j ∨ j = i) (SumNext Q F i)) →
    C I H

theorem index_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (s : ∀ i, I i → ∃ a, u' i a) : ∃ a, H u' a := by
  refine sum (fun S F => (∀ i, S i → ∃ a, u' i a) → ∃ a, F u' a)
    (fun _ => ⟨o,rfl⟩) ?_ s
  intro S F i ih _ all
  obtain ⟨a,ha⟩ := ih (fun j hj => all j (.inl hj))
  obtain ⟨b,hb⟩ := all i (.inr rfl)
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,a,b,ha,hb,ab⟩

theorem index_map (sum : IndexSum Q o I H) (h : H u' x)
    (step : ∀ i a, I i → u' i a → v' i a) : H v' x := by
  refine sum (fun S F => (∀ i a, S i → u' i a → v' i a) → ∀ x, F u' x → F v' x)
    (fun _ _ r => r) ?_ step x h
  rintro S F i ih _ all x ⟨a,b,ha,hb,ab⟩
  exact ⟨a,b,ih (fun j y hj => all j y (.inl hj)) _ ha,all i b (.inr rfl) hb,ab⟩

end

/-! ## RHBiSum -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {L : X → X → X → Prop} {g h : X}
variable {F : X × X}
variable {ι : Type} {I J : ι → Prop} {α : ι}
variable {H : (ι → X → Prop) → X → Prop}

theorem bi_relabel (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R S : ι → X → Prop} (h : H R x)
    (map : ∀ i t, I i → R i t → S i t) (xy : SameRow Q x y) : H S y := by
  have step := index_map sum h map
  refine sum (fun J F => J α → F S x → F S y) (fun h => h.elim) ?_ hi step
  rintro J F i _ _ _ ⟨u,v,p,q,r⟩
  exact ⟨u,v,p,q,(ag_rows w am_refl am_refl xy).mp r⟩

/-- Reassociation of a nonempty sum accepts any representative of the
    result. During the induction the empty sum retains its literal output. -/
theorem bi_sum_scale (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R S : ι → X → Prop} (h : H R x) (ax : am_mul Q e o a x y)
    (step : ∀ i b c, I i → R i b → am_mul Q e o a b c → S i c) : H S y := by
  have ra := ad_axis w ax
  have gen : ∃ z, H S z ∧ am_mul Q e o a x z := by
    refine sum (fun J F => (∀ i b c, J i → R i b → am_mul Q e o a b c → S i c) →
      ∀ x, F R x → ∃ z, F S z ∧ am_mul Q e o a x z) ?_ ?_ step x h
    · intro _ x hx
      cases hx
      exact ⟨o,rfl,am_zero_right w ra⟩
    rintro J F i ih _ all x ⟨b,c,p,q,bc⟩
    obtain ⟨u,s,m⟩ := ih (fun j d t hj => all j d t (.inl hj)) b p
    obtain ⟨v,n,_⟩ := am_total w ra c
    obtain ⟨z,g,_⟩ := am_total w ra x
    exact ⟨z,⟨u,v,s,all i c v (.inr rfl) q n,ag_distrib w bc m n g⟩,g⟩
  obtain ⟨z,k,p⟩ := gen
  exact bi_relabel w sum hi k (fun _ _ _ v => v) (am_congr w p ax am_refl am_refl)

theorem bi_sum_add (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R S : ι → X → Prop} (left : H R a) (right : H S b)
    (add : IntrinsicSum Q a b t) :
    H (fun i z => ∃ x y, R i x ∧ S i y ∧ IntrinsicSum Q x y z) t := by
  let L := fun i z => ∃ x y, R i x ∧ S i y ∧ IntrinsicSum Q x y z
  have gen : ∃ c, H L c ∧ IntrinsicSum Q a b c := by
    refine sum (fun _ F => ∀ a b, F R a → F S b → ∃ c, F L c ∧ IntrinsicSum Q a b c)
      ?_ ?_ a b left right
    · intro a b ha hb
      cases ha
      cases hb
      exact ⟨o,rfl,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
    rintro _ _ i ih _ u v ⟨p,q,hp,hq,pq⟩ ⟨r,s,hr,hs,rs⟩
    obtain ⟨k,f,pr⟩ := ih p r hp hr
    obtain ⟨l,qs⟩ := (an_group w).reversible.toProbeSum.total q s
    obtain ⟨c,uv⟩ := (an_group w).reversible.toProbeSum.total u v
    exact ⟨c,⟨k,l,f,⟨q,s,hq,hs,qs⟩,raq_medial w pq rs pr qs uv⟩,uv⟩
  obtain ⟨z,h,s⟩ := gen
  exact bi_relabel w sum hi h (fun _ _ _ v => v) ((an_group w).single s add)

end

/-! ## RHBiUnique -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o a b i : X}
variable {h : X}
variable {F : X × X}
variable {ι : Type} {I : ι → Prop} {α β : ι}
variable {H : (ι → X → Prop) → X → Prop}

/-- Equality is decidable as a proposition on the enumerated labels. -/
theorem bi_cases (sum : IndexSum Q o I H) (hi : I α) (hj : I β) : α = β ∨ α ≠ β := by
  refine sum (fun S _ => S α → S β → α = β ∨ α ≠ β) (fun h => h.elim) ?_ hi hj
  rintro S F i ih fresh (a|rfl) (b|rfl)
  · exact ih a b
  · exact .inr (fun eq => fresh (eq ▸ a))
  · exact .inr (fun eq => fresh (eq.symm ▸ b))
  exact .inl rfl

end

/-! ## RHIndexConjugate -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b x y : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {i j : ι}

/-- Conjugate sums by matching the individual readings. -/
theorem index_sum_star (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    {u v : ι → X → Prop} (one : H u x) (two : H v y)
    (step : ∀ i a b, I i → u i a → v i b → am_star Q e o a b) :
    am_star Q e o x y := by
  refine sum (fun S L => (∀ i a b, S i → u i a → v i b → am_star Q e o a b) →
    ∀ x y, L u x → L v y → am_star Q e o x y) ?_ ?_ step x y one two
  · intro _ a b ha hb
    cases ha
    cases hb
    exact am_star_zero
  rintro S L i ih _ all a b ⟨p,q,hp,hq,pq⟩ ⟨r,s,hr,hs,rs⟩
  exact ap_star_add w (ih (fun j k l hj => all j k l (.inl hj)) p r hp hr)
    (all i q s (.inr rfl) hq hs) pq rs

end

/-! ## RHIndexPair -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b t x : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {u v : ι → X}

/-- The label-space Hermitian form sums the conjugate products with the
    summation graph of the given enumeration. -/
def IndexPair (Q : X → X → Prop) (e o : X) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (u v : ι → X) (t : X) :=
  H (fun i a => ∃ b, am_star Q e o (v i) b ∧ am_mul Q e o (u i) b a) t

theorem index_pair_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ru : ∀ i, I i → Aligned Q e (u i)) (rv : ∀ i, I i → Aligned Q e (v i)) :
    ∃ t, IndexPair Q e o H u v t := by
  unfold IndexPair
  refine index_total w sum ?_
  intro i hi
  obtain ⟨b,_,vb,_⟩ := am_star_total w (rv i hi)
  obtain ⟨a,ub,_⟩ := am_total w (ru i hi) b
  exact ⟨a,b,vb,ub⟩

/-- A diagonal reading vanishes exactly when every included coordinate
    vanishes. This also handles the empty packet. -/
theorem index_pair_diag (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (h : IndexPair Q e o H u u t) :
    ro_real_square Q e o t ∧ (SameRow Q t o ↔ ∀ i, I i → SameRow Q (u i) o) := by
  refine sum (fun S F => ∀ z, IndexPair Q e o F u u z →
    ro_real_square Q e o z ∧ (SameRow Q z o ↔ ∀ i, S i → SameRow Q (u i) o)) ?_ ?_ t h
  · intro z hz
    change z = o at hz
    subst z
    exact ⟨ro_zero,fun _ _ hi => hi.elim,fun _ => am_refl⟩
  intro S F j ih _ z hz
  obtain ⟨p,q,prev,term,add⟩ := hz
  obtain ⟨np,zero⟩ := ih p prev
  have nq : ro_real_square Q e o q := by
    obtain ⟨_,star,mul⟩ := term
    exact rr_norm w star mul
  have last := norm_zero w (x:=u j) (a:=q) term
  refine ⟨ro_add w np nq add,?_,?_⟩
  · intro zz i hi
    have split := ro_proper w np nq ((ag_rows w am_refl am_refl zz).mp add)
    rcases hi with old|rfl
    · exact zero.mp split.1 i old
    exact last.mp split.2
  intro all
  have po := zero.mpr (fun i hi => all i (.inl hi))
  have qo := last.mpr (all j (.inr rfl))
  exact (an_group w).single ((ag_rows w po qo am_refl).mp add)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1

end

/-! ## RHIndexSpectrum -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o d : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {u' : ι → X → Prop}

/-- A nonzero total supplies a label at which both scalar actions can be read. -/
theorem index_live_label (sum : IndexSum Q o I H) (h : H u' d)
    (nd : ¬ SameRow Q d o) : ∃ i, I i := by
  refine sum (fun S F => F u' d → ∃ i, S i) ?_ ?_ h
  · intro hd
    change d = o at hd
    subst d
    exact (nd am_refl).elim
  exact fun _ _ i _ _ _ => ⟨i,.inr rfl⟩

end

/-! ## RHLineBasis -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k l : X}
variable {A U : X × X × X}

theorem hp_smul_total (w : rw_marked Q e o f M D P) (rl : Aligned Q e l)
    (A : X × X × X) : ∃ U, hp_smul Q e o l A U := by
  obtain ⟨i,ai,_⟩ := am_total w rl A.1
  obtain ⟨j,bj,_⟩ := am_total w rl A.2.1
  obtain ⟨k,ck,_⟩ := am_total w rl A.2.2
  exact ⟨(i,j,k),ai,bj,ck⟩

end

/-! ## RHLocalUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d m t u v x y z : X}
variable {h : X}
variable {R : X → X → Prop}

/-- When the blank is re-evaluated, a contact agreeing transversely
    with the unit is an admissible output of the very same diagram. -/
theorem local_at_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (xe : Q x e) (same : Contact.Agree Q f x e) : LocalAnchor Q e f d o x := by
  obtain ⟨oe,a,b,c,u,ea,oa,fb,ab,ce,bc,eu,uc,ee⟩ :=
    local_origin (d:=d) sym loop zero rot fe
  have read := (frame_directional sym).mpr (rb_shift_meet sym xe loop)
  exact ⟨fun t ft => (oe t ft).trans (same t ft).symm,a,b,c,u,ea,oa,fb,ab,ce,bc,eu,uc,
    fun t et => (read t et).trans (ee t et)⟩

/-- Every forward-compatible rule assigns a unique row at each
    input. For an actual test the direction is automatically live. -/
theorem local_deterministic (sym : ∀ x y, Q x y → Q y x)
    (m : ContactForward Q f M) (xu : M x u) (xv : M x v) : Contact.Row Q u v := by
  intro t
  have test (nt : ¬ Origin Q t) : Q u t ↔ Q v t :=
    m.2.1 nt xu xv (fun _ _ => Iff.rfl) t (.inl rfl)
  exact ⟨fun h => (test (fun z => z u (sym _ _ h))).mp h,
    fun h => (test (fun z => z v (sym _ _ h))).mpr h⟩

/-- Every compatible step yields an ordinary forward change and
    the contact restriction simultaneously. No chosen d is retained. -/
theorem local_step_data (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (step : ContactForward Q f (LocalStep Q e f)) :
    (∀ x, Q x e → Contact.Agree Q f x e → Contact.Row Q x e) ∧
    (∃ y, LocalStep Q e f f y ∧ Q y e) := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  obtain ⟨_,d,de,df,_⟩ := step.1 o
  refine ⟨?_,d,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩
  intro x xe fx
  exact local_deterministic sym step
    (show LocalStep Q e f o x from ⟨d,de,df,local_at_blank sym loop zero rot fe xe fx⟩)
    (show LocalStep Q e f o e from ⟨d,de,df,local_origin sym loop zero rot fe⟩)

end

/-! ## RHPointScale -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i l m n r u v x : X}
variable {h : X}
variable {sign : Bool}
variable {a' x' : X}

theorem hs_norm (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x a x r) (lm : am_star Q e o l m)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x')
    (norm : am_mul Q e o l m n) (nr : am_mul Q e o n r u) :
    hs_pair Q e o sign a' x' a' x' u := by
  obtain ⟨i,mi,_⟩ := am_total w (am_star_axis w (am_star_rev w lm)) r
  obtain ⟨v,lv,_⟩ := am_total w (ad_axis w la) i
  have vu := am_congr w (am_compose w norm mi lv) nr am_refl am_refl
  exact hs_first w (hs_second w h lm la lx mi) la lx (am_move w lv am_refl am_refl vu)

end

/-! ## RHVolumeMatrix -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l p q r s t u v z : X}
variable {g h : X}
variable {A B C F G H T U V W : X × X × X}

theorem hp_wedge_unique (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C) (g : hp_wedge Q e o A B T) : hp_same Q C T :=
  ⟨hp_minor_unique w h.1 g.1,hp_minor_unique w h.2.1 g.2.1,hp_minor_unique w h.2.2 g.2.2⟩

/-- A row can be renamed without changing the represented dot product. -/
theorem hp_dot_move (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (rs : SameRow Q r s) : hp_dot Q e o A B s := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := h
  exact ⟨i,j,k,t,ai,bj,ck,jk,(ag_rows w am_refl am_refl rs).mp it⟩

theorem hp_dot_axis (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (h : hp_dot Q e o A B r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := h
  exact an_sum_axis w (am_closed w ai hb.1)
    (an_sum_axis w (am_closed w bj hb.2.1) (am_closed w ck hb.2.2) jk) it

theorem hp_dot_unique (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (g : hp_dot Q e o A B s) : SameRow Q r s := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := h
  obtain ⟨_,_,_,_,ap,bq,cu,qu,pv⟩ := g
  have group := an_group w
  have tv := group.single ((ag_rows w (am_congr w bj bq am_refl am_refl)
    (am_congr w ck cu am_refl am_refl) am_refl).mp jk) qu
  exact group.single ((ag_rows w (am_congr w ai ap am_refl am_refl) tv am_refl).mp it) pv

theorem hp_dot_annul_right (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (ab : hp_wedge Q e o A B C) : hp_dot Q e o B C o := by
  obtain ⟨_,i,j,k,t,ai,bj,ck,jk,_⟩ := hp_dot_total w hb C
  exact ⟨i,j,k,t,ai,bj,ck,jk,hp_second_dot w hb ab ai bj ck jk⟩

/-- Exchange the second and third entries by polarizing in the second slot. -/
theorem hp_exchange_right (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (af : hp_wedge Q e o A F G)
    (bg : hp_dot Q e o B G s) (fc : hp_dot Q e o F C r) : IntrinsicSum Q r s o := by
  obtain ⟨U,bf⟩ := hp_add_total w B F
  obtain ⟨V,cg⟩ := hp_add_total w C G
  have hu : hp_axes Q e U := ⟨an_sum_axis w hb.1 hf.1 bf.1,
    an_sum_axis w hb.2.1 hf.2.1 bf.2.1,an_sum_axis w hb.2.2 hf.2.2 bf.2.2⟩
  have au : hp_wedge Q e o A U V :=
    ⟨hp_minor_right w ab.1 af.1 bf.2.1 bf.2.2 cg.1,
     hp_minor_right w ab.2.1 af.2.1 bf.2.2 bf.1 cg.2.1,
     hp_minor_right w ab.2.2 af.2.2 bf.1 bf.2.1 cg.2.2⟩
  have hv := hp_wedge_axes w hu au
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨t,sr⟩ := g.reversible.toProbeSum.total s r
  have bv := hp_dot_add w (hp_dot_annul_right w hb ab) bg cg (zero s).1
  have fv := hp_dot_add w fc (hp_dot_annul_right w hf af) cg (zero r).2
  have vu := hp_dot_add w (hp_dot_swap w hv bv) (hp_dot_swap w hv fv) bf sr
  have eq := hp_dot_unique w (hp_dot_swap w hu vu) (hp_dot_annul_right w hu au)
  exact an_swap w ((ag_rows w am_refl am_refl eq).mp sr)

/-- Two exchanges preserve the actual volume row, including zero. -/
theorem hp_cyclic (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (bf : hp_wedge Q e o B F G)
    (fc : hp_dot Q e o F C r) : hp_dot Q e o A G r := by
  obtain ⟨U,au⟩ := hp_total w ha F
  obtain ⟨_,bu⟩ := hp_dot_total w hb U
  obtain ⟨_,ag⟩ := hp_dot_total w ha G
  have first := hp_exchange_right w hb hf ab au bu fc
  have second := hp_exchange w ha hf hb au bf ag bu
  exact hp_dot_move w ag (an_unique w second (an_swap w first))

/-- A matrix is given by its three columns. Each output entry is a
    contraction of the input with a row of that matrix. -/
def hp_mulVec (Q : X → X → Prop) (e o : X) (F G H A U : X × X × X) :=
  hp_dot Q e o A (F.1,G.1,H.1) U.1 ∧
  hp_dot Q e o A (F.2.1,G.2.1,H.2.1) U.2.1 ∧
  hp_dot Q e o A (F.2.2,G.2.2,H.2.2) U.2.2

/-- The determinant is H contracted with the alternating minors of F,G. -/
def hp_det (Q : X → X → Prop) (e o : X) (F G H : X × X × X) (d : X) :=
  hp_axes Q e F ∧ hp_axes Q e G ∧ hp_axes Q e H ∧
  ∃ C, hp_wedge Q e o F G C ∧ hp_dot Q e o H C d

theorem hp_det_total (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) :
    ∃ d, hp_det Q e o F G H d := by
  obtain ⟨C,fg⟩ := hp_total w hf G
  obtain ⟨d,hc⟩ := hp_dot_total w hh C
  exact ⟨d,hf,hg,hh,C,fg,hc⟩

theorem hp_det_axis (w : rw_marked Q e o f M D P)
    (h : hp_det Q e o F G H d) : Aligned Q e d := by
  obtain ⟨_,hg,_,_,fg,hc⟩ := h
  exact hp_dot_axis w (hp_wedge_axes w hg fg) hc

theorem hp_vec_axes (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H)
    (au : hp_mulVec Q e o F G H A U) : hp_axes Q e U :=
  ⟨hp_dot_axis w (B := (F.1,G.1,H.1)) ⟨hf.1,hg.1,hh.1⟩ au.1,
    hp_dot_axis w (B := (F.2.1,G.2.1,H.2.1)) ⟨hf.2.1,hg.2.1,hh.2.1⟩ au.2.1,
    hp_dot_axis w (B := (F.2.2,G.2.2,H.2.2)) ⟨hf.2.2,hg.2.2,hh.2.2⟩ au.2.2⟩

theorem hp_dot_scale (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (la : hp_smul Q e o l A U)
    (lr : am_mul Q e o l r s) : hp_dot Q e o U B s := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := h
  have rl := ad_axis w lr
  obtain ⟨u,li,_⟩ := am_total w rl i
  obtain ⟨v,lj,_⟩ := am_total w rl j
  obtain ⟨z,lk,_⟩ := am_total w rl k
  obtain ⟨p,lt,_⟩ := am_total w rl t
  exact ⟨u,v,z,p,am_compose w la.1 ai li,am_compose w la.2.1 bj lj,
    am_compose w la.2.2 ck lk,ag_distrib w jk lj lk lt,ag_distrib w it li lt lr⟩

theorem hp_dot_left_sum (w : rw_marked Q e o f M D P)
    (hc : hp_axes Q e C) (ac : hp_dot Q e o A C i) (bc : hp_dot Q e o B C j)
    (ab : hp_add Q A B U) (ij : IntrinsicSum Q i j k) : hp_dot Q e o U C k := by
  have left {T : X × X × X} {r : X} (h : hp_dot Q e o T C r) : hp_axes Q e T := by
    obtain ⟨_,_,_,_,ai,bj,ck,_⟩ := h
    exact ⟨ad_axis w ai,ad_axis w bj,ad_axis w ck⟩
  have ha := left ac
  have hb := left bc
  have hu : hp_axes Q e U := ⟨an_sum_axis w ha.1 hb.1 ab.1,
    an_sum_axis w ha.2.1 hb.2.1 ab.2.1,an_sum_axis w ha.2.2 hb.2.2 ab.2.2⟩
  exact hp_dot_swap w hu (hp_dot_add w (hp_dot_swap w hc ac) (hp_dot_swap w hc bc) ab ij)

/-- Contracting after a matrix action gives the three old column readings
    combined with the input coefficients. -/
theorem hp_contract (w : rw_marked Q e o f M D P)
    (hc : hp_axes Q e C) (au : hp_mulVec Q e o F G H A U)
    (fc : hp_dot Q e o F C i) (gc : hp_dot Q e o G C j) (hc' : hp_dot Q e o H C k)
    (abc : hp_dot Q e o A (i,j,k) r) : hp_dot Q e o U C r := by
  obtain ⟨⟨p,q,u,v,ap,bq,cu,qu,pv⟩,⟨p',q',u',v',ap',bq',cu',qu',pv'⟩,
    p'',q'',u'',v'',ap'',bq'',cu'',qu'',pv''⟩ := au
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := abc
  have af : hp_smul Q e o A.1 F (p,p',p'') := ⟨ap,ap',ap''⟩
  have bg : hp_smul Q e o A.2.1 G (q,q',q'') := ⟨bq,bq',bq''⟩
  have ch : hp_smul Q e o A.2.2 H (u,u',u'') := ⟨cu,cu',cu''⟩
  have tail : hp_add Q (q,q',q'') (u,u',u'') (v,v',v'') := ⟨qu,qu',qu''⟩
  have full : hp_add Q (p,p',p'') (v,v',v'') U := ⟨pv,pv',pv''⟩
  exact hp_dot_left_sum w hc (hp_dot_scale w fc af ai)
    (hp_dot_left_sum w hc (hp_dot_scale w gc bg bj) (hp_dot_scale w hc' ch ck) tail jk) full it

theorem hp_det_unique (w : rw_marked Q e o f M D P)
    (h : hp_det Q e o F G H i) (g : hp_det Q e o F G H j) : SameRow Q i j := by
  obtain ⟨_,_,_,C,fg,hc⟩ := h
  obtain ⟨_,_,_,W,uv,hw⟩ := g
  obtain ⟨a,b,c,t,ha,hb,hc',bc,sum⟩ := hc
  have eq := hp_wedge_unique w fg uv
  exact hp_dot_unique w (B := W) ⟨a,b,c,t,am_move w ha am_refl eq.1 am_refl,
    am_move w hb am_refl eq.2.1 am_refl,am_move w hc' am_refl eq.2.2 am_refl,bc,sum⟩ hw

end

/-! ## RHVolumeAction -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l r x y z : X}
variable {h : X}
variable {A B C F G H I J N S U V W Y Z : X × X × X}

/-- Read a minor of the two images by contracting the input minors with
    the minors of the corresponding pair of matrix rows. -/
theorem hp_minor_read (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (ab : hp_wedge Q e o A B C) (uv : hp_wedge Q e o U V W)
    (au : hp_dot Q e o A U i) (av : hp_dot Q e o A V j)
    (bu : hp_dot Q e o B U k) (bv : hp_dot Q e o B V l)
    (minor : hp_minor Q e o i j k l r) : hp_dot Q e o C W r := by
  obtain ⟨_,cw⟩ := hp_dot_total w (hp_wedge_axes w hb ab) W
  exact hp_dot_move w cw (hp_minor_unique w (hp_binet w hu hv ab uv au av bu bv cw) minor)

/-- The columns of the cofactor matrix are G × H, H × F and F × G.
    This calculation includes dependent columns. -/
theorem hp_cofactor (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) (hb : hp_axes Q e B)
    (gh : hp_wedge Q e o G H I) (hf' : hp_wedge Q e o H F J) (fg : hp_wedge Q e o F G N)
    (ab : hp_wedge Q e o A B C) (au : hp_mulVec Q e o F G H A U)
    (bv : hp_mulVec Q e o F G H B V) (uv : hp_wedge Q e o U V W) :
    hp_mulVec Q e o I J N C W := by
  have h₀ : hp_axes Q e (F.1,G.1,H.1) := ⟨hf.1,hg.1,hh.1⟩
  have h₁ : hp_axes Q e (F.2.1,G.2.1,H.2.1) := ⟨hf.2.1,hg.2.1,hh.2.1⟩
  have h₂ : hp_axes Q e (F.2.2,G.2.2,H.2.2) := ⟨hf.2.2,hg.2.2,hh.2.2⟩
  have m₀ : hp_wedge Q e o (F.2.1,G.2.1,H.2.1) (F.2.2,G.2.2,H.2.2) (I.1,J.1,N.1) :=
    ⟨hp_transpose w hh.2.1 gh.1,hp_transpose w hf.2.1 hf'.1,hp_transpose w hg.2.1 fg.1⟩
  have m₁ : hp_wedge Q e o (F.2.2,G.2.2,H.2.2) (F.1,G.1,H.1) (I.2.1,J.2.1,N.2.1) :=
    ⟨hp_transpose w hh.2.2 gh.2.1,hp_transpose w hf.2.2 hf'.2.1,hp_transpose w hg.2.2 fg.2.1⟩
  have m₂ : hp_wedge Q e o (F.1,G.1,H.1) (F.2.1,G.2.1,H.2.1) (I.2.2,J.2.2,N.2.2) :=
    ⟨hp_transpose w hh.1 gh.2.2,hp_transpose w hf.1 hf'.2.2,hp_transpose w hg.1 fg.2.2⟩
  exact ⟨hp_minor_read w hb h₁ h₂ ab m₀ au.2.1 au.2.2 bv.2.1 bv.2.2 uv.1,
    hp_minor_read w hb h₂ h₀ ab m₁ au.2.2 au.1 bv.2.2 bv.1 uv.2.1,
    hp_minor_read w hb h₀ h₁ ab m₂ au.1 au.2.1 bv.1 bv.2.1 uv.2.2⟩

/-- Transposing the original matrix after the cofactor action multiplies
    each input row by its determinant. No division occurs. -/
theorem hp_adjugate (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) (hc : hp_axes Q e C)
    (gh : hp_wedge Q e o G H I) (hf' : hp_wedge Q e o H F J) (fg : hp_wedge Q e o F G N)
    (hn : hp_dot Q e o H N d) (cw : hp_mulVec Q e o I J N C W)
    (dc : hp_smul Q e o d C S) :
    hp_dot Q e o F W S.1 ∧ hp_dot Q e o G W S.2.1 ∧ hp_dot Q e o H W S.2.2 := by
  have hi := hp_wedge_axes w hh gh
  have hj := hp_wedge_axes w hf hf'
  have hn' := hp_wedge_axes w hg fg
  have fi := hp_cyclic w hf hg hh fg gh hn
  have gj := hp_cyclic w hg hh hf gh hf' fi
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a := am_zero_right w hc.1
  have b := am_zero_right w hc.2.1
  have c := am_zero_right w hc.2.2
  have x : hp_dot Q e o C (d,o,o) S.1 :=
    ⟨S.1,o,o,o,aq_comm w dc.1 hc.1,b,c,(zero o).1,(zero S.1).2⟩
  have y : hp_dot Q e o C (o,d,o) S.2.1 :=
    ⟨o,S.2.1,o,S.2.1,a,aq_comm w dc.2.1 hc.2.1,c,(zero S.2.1).2,(zero S.2.1).1⟩
  have z : hp_dot Q e o C (o,o,d) S.2.2 :=
    ⟨o,o,S.2.2,S.2.2,a,b,aq_comm w dc.2.2 hc.2.2,(zero S.2.2).1,(zero S.2.2).1⟩
  exact ⟨hp_dot_swap w hf (hp_contract w hf cw (hp_dot_swap w hi fi)
      (hp_dot_swap w hj (hp_dot_annul_right w hf hf')) (hp_dot_swap w hn' (hp_dot_annul w hf fg)) x),
    hp_dot_swap w hg (hp_contract w hg cw (hp_dot_swap w hi (hp_dot_annul w hg gh))
      (hp_dot_swap w hj gj) (hp_dot_swap w hn' (hp_dot_annul_right w hg fg)) y),
    hp_dot_swap w hh (hp_contract w hh cw (hp_dot_swap w hi (hp_dot_annul_right w hh gh))
      (hp_dot_swap w hj (hp_dot_annul w hh hf')) (hp_dot_swap w hn' hn) z)⟩

/-- Transport the volume functional with given representatives of the
    initial and final alternating minors. -/
theorem hp_volume_dot (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (hb : hp_axes Q e B) (hy : hp_axes Q e Y)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (yz : hp_mulVec Q e o F G H Y Z) (ab : hp_wedge Q e o A B C)
    (uv : hp_wedge Q e o U V W) (yc : hp_dot Q e o Y C i) (di : am_mul Q e o d i r) :
    hp_dot Q e o Z W r := by
  obtain ⟨hf,hg,hh,N,fg,hn⟩ := det
  obtain ⟨I,gh⟩ := hp_total w hg H
  obtain ⟨J,hf'⟩ := hp_total w hh F
  have cw := hp_cofactor w hf hg hh hb gh hf' fg ab au bv uv
  have hc := hp_wedge_axes w hb ab
  have hw := hp_wedge_axes w (hp_vec_axes w hf hg hh bv) uv
  obtain ⟨S,dc⟩ := hp_smul_total w (ad_axis w di) C
  obtain ⟨fw,gw,hw'⟩ := hp_adjugate w hf hg hh hc gh hf' fg hn cw dc
  have sy := hp_dot_scale w (hp_dot_swap w hc yc) dc di
  exact hp_contract w hw yz fw gw hw' (hp_dot_swap w hy sy)

/-- Determinant transport for every matrix, including singular matrices. -/
theorem hp_volume_mulVec (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (vol : hp_det Q e o A B Y i)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (yz : hp_mulVec Q e o F G H Y Z) (di : am_mul Q e o d i r) : hp_det Q e o U V Z r := by
  obtain ⟨_,hb,hy,C,ab,yc⟩ := vol
  have hu := hp_vec_axes w det.1 det.2.1 det.2.2.1 au
  have hv := hp_vec_axes w det.1 det.2.1 det.2.2.1 bv
  have hz := hp_vec_axes w det.1 det.2.1 det.2.2.1 yz
  obtain ⟨W,uv⟩ := hp_total w hu V
  exact ⟨hu,hv,hz,W,uv,hp_volume_dot w det hb hy au bv yz ab uv yc di⟩

theorem hp_volume_exact (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d) (vol : hp_det Q e o A B Y i)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (yz : hp_mulVec Q e o F G H Y Z) :
    hp_det Q e o U V Z r ↔ am_mul Q e o d i r := by
  refine ⟨?_,hp_volume_mulVec w det vol au bv yz⟩
  intro h
  obtain ⟨_,di,_⟩ := am_total w (hp_det_axis w det) i
  have eq := hp_det_unique w (hp_volume_mulVec w det vol au bv yz di) h
  exact am_move w di am_refl am_refl eq

end

/-! ## RHGramVolume -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p q r s u v x y z : X}
variable {h : X}
variable {sign : Bool}
variable {A B C F G H I J N S T U V W Z : X × X × X}

/-- Cyclically permute the three columns without changing the reading. -/
theorem hp_rotate_det (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C d) : hp_det Q e o B C A d := by
  obtain ⟨ha,hb,hc,T,ab,ct⟩ := vol
  obtain ⟨U,bc⟩ := hp_total w hb C
  exact ⟨hb,hc,ha,U,bc,hp_cyclic w ha hb hc ab bc ct⟩

/-- Transposing exchanges two positive terms in the cofactor expansion.
    The first cofactor and both subtracted terms are unchanged. -/
theorem hp_transpose_det (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C d) :
    hp_det Q e o (A.1,B.1,C.1) (A.2.1,B.2.1,C.2.1) (A.2.2,B.2.2,C.2.2) d := by
  obtain ⟨hb,hc,ha,T,bc,at'⟩ := hp_rotate_det w vol
  obtain ⟨i,j,k,l,ai,bj,ck,jk,il⟩ := at'
  obtain ⟨rfg,rdi,fg,di,df⟩ := bc.2.1
  obtain ⟨rdh,reg,dh,eg,ed⟩ := bc.2.2
  obtain ⟨p,_,_,hc',bi,bh⟩ := hp_minor_total w hc.2.1 ha.2.1 C.2.2 A.2.2
  obtain ⟨q,_,_,bf,ec,eb⟩ := hp_minor_total w ha.2.1 hb.2.1 A.2.2 B.2.2
  have switch {a b x y u z : X} (ax : am_mul Q e o a x y) (by' : am_mul Q e o b y u)
      (bx : am_mul Q e o b x z) : am_mul Q e o a z u := by
    obtain ⟨_,az,_⟩ := am_total w (ad_axis w ax) z
    exact am_move w az am_refl am_refl (am_rev (az_actions w (ap_star_add w) ax by' bx az))
  obtain ⟨a,bfg,_⟩ := am_total w ha.2.1 rfg
  obtain ⟨b,bdi,_⟩ := am_total w ha.2.1 rdi
  obtain ⟨c,cdh,_⟩ := am_total w ha.2.2 rdh
  obtain ⟨r,ceg,_⟩ := am_total w ha.2.2 reg
  obtain ⟨u,dp,_⟩ := am_total w hb.1 p
  obtain ⟨v,gq,_⟩ := am_total w hc.1 q
  have bj' := ag_distrib w df bdi bj bfg
  have ck' := ag_distrib w ed ceg ck cdh
  have dp' := ag_distrib w bh (switch di bdi bi) dp (switch dh cdh (aq_comm w hc' ha.2.2))
  have gq' := ag_distrib w eb
    (switch (aq_comm w eg hc.1) ceg (aq_comm w ec ha.2.2)) gq
    (switch (aq_comm w fg hc.1) bfg bf)
  have group := an_group w
  obtain ⟨_,br⟩ := group.reversible.toProbeSum.total b r
  obtain ⟨_,ac⟩ := group.reversible.toProbeSum.total a c
  obtain ⟨_,uv⟩ := group.reversible.toProbeSum.total u v
  have eq := group.cancel (raq_medial w dp' gq' br uv (an_swap w ac))
    (raq_medial w bj' ck' br jk ac) am_refl
  have rot : hp_det Q e o (A.2.1,B.2.1,C.2.1) (A.2.2,B.2.2,C.2.2) (A.1,B.1,C.1) d :=
    ⟨⟨ha.2.1,hb.2.1,hc.2.1⟩,⟨ha.2.2,hb.2.2,hc.2.2⟩,⟨ha.1,hb.1,hc.1⟩,(T.1,p,q),
     ⟨hp_transpose w hc.2.1 bc.1,⟨_,_,hc',bi,bh⟩,⟨_,_,bf,ec,eb⟩⟩,
     i,u,v,l,ai,dp,gq,(ag_rows w am_refl am_refl eq).mp uv,il⟩
  exact hp_rotate_det w (hp_rotate_det w rot)

/-- The correction on the last two coordinates contributes its sign
    twice. Only conjugation survives on the three-column determinant. -/
theorem hp_correct_det (w : rw_marked Q e o f M D P) (vol : hp_det Q e o A B C d)
    (au : hp_correct Q e o sign A U) (bv : hp_correct Q e o sign B V)
    (cz : hp_correct Q e o sign C Z) (hu : hp_axes Q e U)
    (hv : hp_axes Q e V) (hz : hp_axes Q e Z) (dm : am_star Q e o d m) :
    hp_det Q e o U V Z m := by
  obtain ⟨_,hb,hc,T,ab,ct⟩ := vol
  obtain ⟨W,tw,hw⟩ := hp_correct_total w sign (hp_wedge_axes w hb ab)
  obtain ⟨x,cx⟩ := hp_coords_total w hc
  obtain ⟨y,wy⟩ := hp_coords_total w hw
  have cw := hp_evaluate w cx wy tw ct
  have wz := hp_read_dot w wy cx (hp_correct_rev w cz) (hs_swap w cw dm)
  exact ⟨hu,hv,hz,W,hp_correct_wedge w au bv tw ab,hp_dot_swap w hz wz⟩

/-- A column of the Gram matrix, with the variable vector in the first
    slot. This is the transpose of the convention with first slot on rows. -/
def hp_gram_column (Q : X → X → Prop) (e o : X) (sign : Bool)
    (a x b y c z l u : X) (T : X × X × X) : Prop :=
  hs_pair Q e o sign l u a x T.1 ∧ hs_pair Q e o sign l u b y T.2.1 ∧
    hs_pair Q e o sign l u c z T.2.2

/-- The mixed three-column Gram determinant is the first determinant
    times the adjoint of the second. No independence or nonnull condition
    on either triple is required. -/
theorem hp_mixed_gram_det (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y) (cz : hp_coords Q e o f C z)
    (fu : hp_coords Q e o f F u) (gv : hp_coords Q e o f G v) (hs : hp_coords Q e o f H s)
    (vol : hp_det Q e o A B C d) (other : hp_det Q e o F G H i) (dm : am_star Q e o d m)
    (fl : hp_gram_column Q e o sign A.1 x B.1 y C.1 z F.1 u I)
    (gl : hp_gram_column Q e o sign A.1 x B.1 y C.1 z G.1 v J)
    (hl : hp_gram_column Q e o sign A.1 x B.1 y C.1 z H.1 s N) :
    hp_det Q e o I J N r ↔ am_mul Q e o i m r := by
  obtain ⟨U,au,hu⟩ := hp_correct_total w sign ax.1
  obtain ⟨V,bv,hv⟩ := hp_correct_total w sign by'.1
  obtain ⟨Z,cl,hz⟩ := hp_correct_total w sign cz.1
  have det := hp_transpose_det w (hp_correct_det w vol au bv cl hu hv hz dm)
  have col {R S : X × X × X} {k : X} (rk : hp_coords Q e o f R k)
      (col' : hp_gram_column Q e o sign A.1 x B.1 y C.1 z R.1 k S) :
      hp_mulVec Q e o (U.1,V.1,Z.1) (U.2.1,V.2.1,Z.2.1) (U.2.2,V.2.2,Z.2.2) R S :=
    ⟨hp_read_dot w rk ax (hp_correct_rev w au) col'.1,
     hp_read_dot w rk by' (hp_correct_rev w bv) col'.2.1,
     hp_read_dot w rk cz (hp_correct_rev w cl) col'.2.2⟩
  exact (hp_volume_exact w det other (col fu fl) (col gv gl) (col hs hl)).trans
    ⟨fun h => aq_comm w h (hp_det_axis w other),fun h => aq_comm w h (hp_det_axis w det)⟩

theorem hp_gram_det (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y) (cz : hp_coords Q e o f C z)
    (vol : hp_det Q e o A B C d) (dm : am_star Q e o d m)
    (aa : hp_gram_column Q e o sign A.1 x B.1 y C.1 z A.1 x I)
    (bb : hp_gram_column Q e o sign A.1 x B.1 y C.1 z B.1 y J)
    (cc : hp_gram_column Q e o sign A.1 x B.1 y C.1 z C.1 z N) :
    hp_det Q e o I J N r ↔ am_mul Q e o d m r :=
  hp_mixed_gram_det w ax by' cz ax by' cz vol vol dm aa bb cc

end

/-! ## RHContactLawConverse -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d i j k p q r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- One change suffices to place the representative. The old
    solution supplies this by composing its two occurrences. -/
theorem contactlaw_reach (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (kt : Q k t) (ka : Contact.A Q k a) :
    Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H k a := by
  have full := unitrow_expand h.2
  obtain ⟨e,ee⟩ := recenter_mark full.2 kt
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover (recenter_at full ee).1
  rcases (reread_axis cells quiet fixed k t a kt).mp ka with zero|⟨H,G,u,p,ku,ua⟩
  · exact .inl zero
  have q := repeat_paired.mp p
  exact .inr ⟨_,_,repeat_paired.mpr (sc_join q q),u,ku,ua⟩

/-- Every possible opposite works, even if it is off the
    reference direction. No uniqueness of point names is needed. -/
theorem contactlaw_all (sym : ∀ x y, Q x y → Q y x)
    (hit : Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u)
    (ub : Contact.Match Q u k k b) (bu : Contact.Match Q b u k a) :
    ∀ v, Contact.Match Q u k k v → Contact.Match Q v u k a := by
  intro v uv
  have vb := raw_chain (raw_flip uv) ub
  exact raw_chain (raw_transpose sym (contactlaw_transport sym hit vb)) bu

theorem contactlaw_recover (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a := by
  have full := unitrow_expand h.2
  have sym := unitrow_reverse h.2.2
  intro r k t x
  constructor
  · intro kt
    obtain ⟨o,d,_,blank,left,_⟩ := (full.2 r k t).mp kt
    obtain ⟨e,ee⟩ := recenter_mark full.2 kt
    obtain ⟨cells,fixed,quiet,order⟩ := table_recover (recenter_at full ee).1
    have old := And.intro cells (And.intro fixed quiet)
    obtain ⟨a,read⟩ := table_read old kt k x
    obtain ⟨u,b,ku,ub,bu⟩ := table_opposite old kt read.1
    refine ⟨o,d,k,a,u,blank,left,recenter_rev left,sym _ _ kt,
      contactlaw_reach h kt read.1,?_,contactlaw_all sym (contactlaw_reach h kt ku.1) ub.2.1 bu⟩
    intro H G p y i j ky yi xj
    have inv := reread_invariant.mp ((reread_transpose cells).mp order) H G p y x i j yi xj
    exact raw_chain (raw_flip inv) (contactlaw_transport sym (contactlaw_reach h kt ky) read.2.1)
  rintro ⟨o,d,z,_,_,blank,left,right,tz,_⟩
  exact (full.2 r k t).mpr ⟨o,d,z,blank,left,right,sym _ _ tz⟩

end

/-! ## RHContactLawReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a b d i j k l r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Substitute the entering link. None of the observations made
    at the returned endpoint needs to change. -/
theorem contactlaw_entry (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (link : PairLink Q r k r y) (kt : Q k t) : Q y t := by
  obtain ⟨o,d,z,a,u,blank,left,rest⟩ := (h r k t k).mp kt
  exact (h r y t k).mpr
    ⟨o,d,z,a,u,blank,recenter_join (recenter_rev link) left,rest⟩

theorem contactlaw_row (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (link : PairLink Q r k r y) :
    Contact.Row Q k y :=
  fun _ => ⟨contactlaw_entry h link,contactlaw_entry h (recenter_rev link)⟩

/-- Read a contact twice. Row equality changes the first argument
    of the second answer before we read the comparison backwards. -/
theorem contactlaw_symmetry (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ k t, Q k t → Q t k := by
  intro k t kt
  obtain ⟨_,_,z,_,_,_,l,r,tz,_⟩ := (h k k t k).mp kt
  have kz := contactlaw_row h (recenter_join l r)
  obtain ⟨o,d,b,a,u,blank,left,right,zb,rest⟩ := (h t t z t).mp tz
  exact (h t t k t).mpr ⟨o,d,b,a,u,blank,left,right,(kz b).mpr zb,rest⟩

theorem contactlaw_reverse (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨contactlaw_symmetry h,recenter_split.mpr ⟨?_,?_⟩⟩
  · intro x y t yt
    obtain ⟨o,d,_,_,_,blank,left,_⟩ := (h x y t y).mp yt
    exact ⟨o,d,blank,left⟩
  exact fun _ _ _ => contactlaw_row h

end

/-! ## RHContactLawReference -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a b d i j k m p r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Recover the comparison at k itself. The returned names can
    vary even when they represent exactly the same row. -/
theorem contactlaw_project (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (kt : Q k t) (x : X) :
    ∃ a u, (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H k a) ∧
    (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q k y →
      H y i → G x j → Contact.Match Q i j y a) ∧
    ∀ v, Contact.Match Q u k k v → Contact.Match Q v u k a := by
  obtain ⟨_,_,z,a,u,_,left,right,_,hit,all,back⟩ := (h k k t x).mp kt
  have kz := contactlaw_row h (recenter_join left right)
  refine ⟨a,u,?_,?_,?_⟩
  · rcases hit with zero|⟨_,_,p,za⟩
    · exact .inl zero
    obtain ⟨b,kb⟩ := p.1.1 k
    exact .inr ⟨_,_,reread_names p,b,kb,contactlaw_image p kz kb za⟩
  · intro H G p y i j ky yi xj
    have yz := am_along (frame_direction.mp (local_incidence ky)) kz
    exact all H G p y i j (local_incidence (frame_direction.mpr yz)) yi xj
  intro v m
  have uz : Contact.Match Q u z u k :=
    raw_transpose (contactlaw_symmetry h) (contactlaw_first (am_rev kz))
  exact raw_chain (back v (raw_chain uz (raw_chain m (contactlaw_first kz))))
    (contactlaw_first (am_rev kz))

end

/-! ## RHContactLawDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a d i j k m p r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Testing the original direction with the identity gives (5). -/
theorem contactlaw_agree (sym : ∀ x y, Q x y → Q y x)
    (all : ∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q k y →
      H y i → G x j → Contact.Match Q i j y a) :
    Contact.Agree Q k x a := by
  intro y ky
  have idp := repeat_paired.mpr (sc_refl Q)
  have test := all Eq Eq idp y y x ky rfl rfl
  have cmp := test Eq Eq idp y y rfl rfl
  exact ⟨fun xy => sym _ _ (cmp.mp (sym _ _ xy)),fun ay => sym _ _ (cmp.mpr (sym _ _ ay))⟩

/-- A positive entry supplies a contact in every direction already
    containing its row. Test that very column. -/
theorem contactlaw_internal (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (xt : Q x t) (kx : Contact.A Q k x) :
    ∃ i, Contact.A Q k i ∧ Q x i := by
  obtain ⟨a,_,hit,all,_⟩ := contactlaw_project h xt t
  have idp := repeat_paired.mpr (sc_refl Q)
  have m := all Eq Eq idp x x t (.inl am_refl) rfl rfl
  have xa := (m Eq Eq idp x x rfl rfl).mp xt
  obtain ⟨_,_,p,ha⟩ := hit.resolve_left (fun z => z x (contactlaw_symmetry h _ _ xa))
  exact ⟨a,(p.1.2.2 ha k).mp kx,xa⟩

/-- A projection on its own direction gives the original row.
    In particular it cannot return a blank in place of a live
    but undetected row. -/
theorem contactlaw_fixed (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (kt : Q k t) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H k x := by
  obtain ⟨a,_,hit,all,_⟩ := contactlaw_project h kt x
  have same := contactlaw_agree (contactlaw_symmetry h) all
  rcases hit with za|⟨H,G,p,ka⟩
  · left
    intro s xs
    obtain ⟨i,ki,xi⟩ := contactlaw_internal h xs kx
    exact za i ((same i ki).mp xi)
  obtain ⟨j,tj⟩ := p.2.1.1 t
  obtain ⟨i,ki,ai⟩ := contactlaw_internal h ((p.2.2 ka tj).mp kt)
    ((p.1.2.2 ka k).mp (.inl am_refl))
  have xa := (p.1.2.2 ka x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp xa) ((same i ki).mpr ai) ai
  exact .inr ⟨_,_,reread_names p,a,ka,am_rev row⟩

end

/-! ## RHContactLawOpposite -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a c d i j k m p r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Take two instances of the same projection, one with each
    paired change. Their common value is eliminated. -/
theorem contactlaw_invariant (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (kt : Q k t) (ky : Contact.A Q k y) (p : Contact.Paired Q H G)
    (yi : H y i) (xj : G x j) : Contact.Match Q y x i j := by
  obtain ⟨_,_,_,all,_⟩ := contactlaw_project h kt x
  have m := all Eq Eq (repeat_paired.mpr (sc_refl Q)) y y x ky rfl rfl
  exact raw_chain m (raw_flip (all H G p y i j ky yi xj))

/-- A live unit sees every aligned name in its own row. -/
theorem contactlaw_named (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (ee : Q e e)
    (ex : Contact.A Q e x) : RawRead Q e e x x := by
  refine ⟨ex,raw_self,?_⟩
  rcases contactlaw_fixed h ee ex with zero|⟨H,G,p,ex'⟩
  · exact .inl zero
  obtain ⟨j,ej⟩ := p.2.1.1 e
  have sym := contactlaw_symmetry h
  exact .inr ⟨G,H,j,repeat_paired.mpr (sc_swap sym (repeat_paired.mp p)),ej,
    sym _ _ ((p.2.2 ex' ej).mp ee)⟩

/-- The implication about opposite readings cannot be vacuous.
    Apply the same projection to its input u. The second name is
    recovered by pulling the unit back along the partner. -/
theorem contactlaw_opposite (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (ee : Q e e) (u : X) :
    ∃ c v, Contact.A Q e c ∧ Contact.A Q e v ∧ Contact.Match Q e u e c ∧
      Contact.Match Q c e e v ∧ Contact.Match Q u e e v := by
  have sym := contactlaw_symmetry h
  obtain ⟨c,_,hit,all,_⟩ := contactlaw_project h ee u
  have m := all Eq Eq (repeat_paired.mpr (sc_refl Q)) e e u (.inl am_refl) rfl rfl
  have pair : Contact.A Q e c ∧ ∃ v, Contact.A Q e v ∧ Contact.Match Q c e e v := by
    rcases hit with zero|⟨H,G,p,ec⟩
    · have along : Contact.A Q e c := .inr (fun ⟨j,_,cj⟩ => zero j cj)
      exact ⟨along,c,along,raw_chain
        (raw_transpose sym (reread_null (e:=c) (a:=e) sym zero zero).2.1)
        (reread_null (e:=e) (a:=c) sym zero zero).2.1⟩
    obtain ⟨v,ve⟩ := p.2.1.2.1 e
    exact ⟨(p.1.2.2 ec e).mp (.inl am_refl),v,(p.2.1.2.2 ve e).mpr (.inl am_refl),
      raw_flip (contactlaw_invariant h ee (.inl am_refl) p ec ve)⟩
  obtain ⟨ec,v,ev,cv⟩ := pair
  exact ⟨c,v,ec,ev,m,cv,raw_chain (raw_transpose sym m) cv⟩

end

/-! ## RHContactLawReading -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a c d i j k l m p r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- The projected name c replaces the unrestricted input u.
    The opposite v and the same c now serve every paired change. -/
theorem contactlaw_uniform (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (ee : Q e e) (x : X) :
    ∃ c v, RawRead Q e e c c ∧ RawRead Q e c e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j →
        Contact.Match Q i j v c := by
  obtain ⟨a,u,_,all,back⟩ := contactlaw_project h ee x
  obtain ⟨c,v,ec,ev,m,cv,uv⟩ := contactlaw_opposite h ee u
  have vu := contactlaw_transport (contactlaw_symmetry h) (contactlaw_fixed h ee ev) m
  refine ⟨c,v,contactlaw_named h ee ec,table_transfer (contactlaw_named h ee ev) cv,?_⟩
  intro H G p i j ei xj
  exact raw_chain (all H G p e i j (.inl am_refl) ei xj)
    (raw_chain (raw_flip (back v uv)) vu)

/-- Recover the earlier two return rules, including detection in
    every matching cell. The proof uses no scalar operations. -/
theorem contactlaw_extract (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,contactlaw_reverse h⟩
  intro k x kk
  obtain ⟨c,v,l,r,all⟩ := contactlaw_uniform h kk x
  refine ⟨c,v,l,r,?_⟩
  intro H G p i j a ki xj
  have m := all H G p i j ki xj
  exact ⟨fun h' => table_transfer (contactlaw_named h kk h'.1) (raw_chain (raw_flip m) h'.2),
    fun h' => ⟨h'.1,raw_chain m h'.2.1⟩⟩

end

/-! ## RHIncidenceClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e s x y z : X}
variable {K L : X → X → X → Prop}
variable {B C : X → X → Prop}

/-- Evaluate the point formulas on either of their own recovered
    relations. Both complete tables return entry by entry. -/
theorem incidence_repeat (s : rax_solution Q e K L) :
    let C := PathCompact Q e
    let B := PathPartner Q e
    (∀ x y z, C x y z ↔ PathCompact (Links C) e x y z) ∧
    (∀ x y z, B x y z ↔ PathPartner (Links C) e x y z) ∧
    (∀ x y z, C x y z ↔ PathCompact (Links B) e x y z) ∧
    (∀ x y z, B x y z ↔ PathPartner (Links B) e x y z) := by
  intro C B
  obtain ⟨left,right⟩ := hs_both_inputs (incidence_equation s).1
  exact ⟨(incidence_equation left).2.2.1,(incidence_equation left).2.2.2,
    (incidence_equation right).2.2⟩

end

/-! ## RHIncidenceLevel -/
section
variable {X : Type}

/-- Compare with the additive opposite in the second position. -/
def PathOpposite (Q : X → X → Prop) (e x y : X) :=
  ∃ n b, (∀ t, ¬ Q b t) ∧ PathSum Q e y n b ∧ Q x n

/-- At the chosen mark, diagonal contact determines the presentation.
    Both branches are formulas on the original relation. -/
def PathLevel (Q : X → X → Prop) (e x y : X) :=
  (Q e e ∧ Q x y) ∨ (¬ Q e e ∧ PathOpposite Q e x y)

end

/-! ## RHIncidenceOpposite -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d n p v x y z : X}
variable {h : X}
variable {T : X → X → Prop}

theorem incidence_opposite (w : rw_marked Q e o f M D P) :
    Equivalent (po_flip Q o) (PathOpposite Q e) := by
  intro x y
  constructor
  · rintro ⟨n,yn,xn⟩
    exact ⟨n,o,ra_origin w,(incidence_sum w).mpr yn,xn⟩
  rintro ⟨n,b,z,yn,xn⟩
  exact ⟨n,(ag_rows w am_refl am_refl ((am_is_zero w).mp z)).mp
    ((incidence_sum w).mp yn),xn⟩

/-- The single diagonal bit at the mark suffices for normalization.
    In the second case the opposite column returns the original
    relation everywhere. -/
theorem incidence_level (w : rw_marked Q e o f M D P) :
    let T := PathLevel Q e
    T e e ∧ (Equivalent Q T ∨ Equivalent (po_flip Q o) T) ∧
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) := by
  intro T
  rcases rt_decide w with loop|off
  · exact ⟨.inl ⟨loop,loop⟩,.inl (fun _ _ => ⟨fun p => .inl ⟨loop,p⟩,
      fun p => (p.resolve_right (fun a => a.1 loop)).2⟩),.inl loop⟩
  have d : Equivalent (po_flip Q o) T := fun x y => (incidence_opposite w x y).trans
    ⟨fun h => .inr ⟨off,h⟩,fun h => (h.resolve_left (fun a => off a.1)).2⟩
  have v := au_marked d (hs_flip_marked w)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  refine ⟨(d e e).mp ⟨n,en,w.1 _ _ ((an_contact w en).resolve_left off)⟩,.inr d,.inr ?_⟩
  intro x y
  apply ((an_flip w).2.1 x y).symm.trans
  apply Iff.trans _ (incidence_opposite v x y)
  apply Iff.trans (bare_opposite (hs_flip_marked w) d x y)
  constructor
  · rintro ⟨b,n,zero,sum,edge⟩
    exact ⟨n,(ag_rows v am_refl am_refl ((am_is_zero v).mp zero)).mp sum,edge⟩
  rintro ⟨n,sum,edge⟩
  exact ⟨o,n,ra_origin v,sum,edge⟩

end

/-! ## RHAxisReadFaces -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i l p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B R T U V : X → X → Prop}

/-- Diagonal normalization retains these same ternary graphs,
    even when more than one point names the same row. -/
theorem axisread_normalize (s : rax_solution Q e K L) :
    PathLevel Q e e e ∧ rax_solution (PathLevel Q e) e K L := by
  obtain ⟨o,f,M,D,P,w,left,right⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨loop,side,_⟩ := incidence_level w
  refine ⟨loop,rax_solution_iff.mpr (au_criterion.mpr ?_)⟩
  rcases side with d|d
  · exact au_transfer d ⟨o,f,M,D,P,w,left,right⟩
  exact au_transfer d (hs_flip_fixed w left right)

/-- A change of unit may change scalar names. Its two contact
    tables still give the same choices of starting relation. -/
theorem axisread_change (s : rax_solution Q e K L)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
    ∀ i U V, rax_solution Q i U V ↔ rax_solution R i U V := by
  have r := (hs_input_faces s).mpr side
  have go {A B : X → X → Prop} {i : X} {U V : X → X → X → Prop}
      (a : rax_solution A e K L) (b : rax_solution B e K L) (t : rax_solution A i U V) :
      rax_solution B i U V := by
    obtain ⟨l,p⟩ := act_same_links a t
    apply (hs_input_faces t).mpr
    rcases (hs_input_faces a).mp b with h|h
    · exact .inl (fun x y => (h x y).trans (l x y))
    exact .inr (fun x y => (h x y).trans (p x y))
  exact fun _ _ _ => ⟨go s r,go r s⟩

/-- Every admissible unit in either presentation recovers the
    given contact relation. The ordered graphs also agree, always
    comparing them at that same unit. -/
theorem axisread_compare (s : rax_solution Q e K L) (ee : Q e e)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) (ii : Q i i) :
    let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b) := by
  obtain ⟨U,V,a⟩ := (act_loop s ee).mpr ii
  have b := (axisread_change s side i U V).mp a
  obtain ⟨loop,c⟩ := axisread_normalize b
  obtain ⟨u,v⟩ := (incidence_equation a).2.2
  obtain ⟨p,q⟩ := (incidence_equation b).2.2
  obtain ⟨r,t⟩ := (incidence_equation c).2.2
  exact ⟨fun x y => (unitrow_readback a ii x y).trans (unitrow_readback c loop x y).symm,
    fun x y z => (u x y z).symm.trans (p x y z),fun x y z => (v x y z).symm.trans (q x y z),
    fun x y z => (u x y z).symm.trans (r x y z),fun x y z => (v x y z).symm.trans (t x y z)⟩

end

/-! ## RHPacketCubic -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j z : X}
variable {ι : Type}
variable {F : ι → ι → X → Prop}

/-- The entrywise cube from the selected equation, taken before
    any quadratic sum over the labels. -/
def PacketCubic (Q : X → X → Prop) (e o : X) {ι : Type}
    (F : ι → ι → X → Prop) (i j : ι) (z : X) :=
  ∃ a, F i j a ∧ hs_cube Q e o a z

end

/-! ## RHPacketInertia -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j m n r t v x y z : X}

/-- The internal noncompact form is |a|² − ⟨x,x⟩, the negative
    of the manuscript convention. Its positive directions are interior.
    Orthogonal to one interior vector, a nonnegative vector must vanish. -/
theorem packet_exclusion (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o false a x a x i) (pos : ro_positive Q e o i)
    (yx : hs_pair Q e o false b y a x o)
    (yy : hs_pair Q e o false b y b y j) (nonneg : ro_real_square Q e o j) :
    SameRow Q b o ∧ SameRow Q y o := by
  rcases ro_cases w b with bo|nb
  · obtain ⟨_,_,_,_,_,bc,y2,neg,total⟩ := yy
    have eq := (rc_add_zero w ((am_zero w bc).mpr (.inl bo))).mp (an_swap w total)
    have opposed := (ag_rows w am_refl eq am_refl).mp neg
    exact ⟨bo,(ah_anisotropic w y2).mp (ro_proper w (ro_diag w y2) nonneg opposed).1⟩
  -- Cancel the leading coordinate of X + mY. Its diagonal would
  -- still be positive, which is impossible on the plane at infinity.
  obtain ⟨c,ac,_⟩ := (an_group w).inverse a
  obtain ⟨m,mb⟩ := ap_divide w (hs_args w yy).1 (az_diff_axis w (hs_args w xx).1 (am_null w) ac) nb
  have rm := ad_axis w mb
  obtain ⟨v,my,_⟩ := am_total w rm y
  obtain ⟨n,hn⟩ := scalar_norm w rm
  obtain ⟨t,nj,_⟩ := am_total w (norm_pair_axis w hn).1 j
  have nt := ro_product w (ro_diag w (norm_pair_axis w hn)) nonneg nj
  obtain ⟨r,mr,mn⟩ := hn
  have vv := hs_norm w yy mr mb my mn nj
  have vx := hs_first w yx mb my (am_zero_right w rm)
  have sum := (an_group w).reversible.toProbeSum
  have zero := sum.zero (ra_origin w)
  obtain ⟨z,xv⟩ := sum.total x v
  obtain ⟨d,it⟩ := sum.total i t
  have zx := hs_add w xx vx ac xv (zero i).2
  have zv := hs_add w (hs_swap w vx am_star_zero) vv ac xv (zero t).1
  have zz := hs_add w (hs_swap w zx (hs_adjoint w xx xx))
    (hs_swap w zv (hs_adjoint w vv vv)) ac xv it
  exact (ball_lift_live w zz (ro_rise w nt pos (an_swap w it)) am_refl).elim

end

/-! ## RHPacketRadical -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}

/-- A zero total can be recorded at the actual origin, including
    the empty enumeration, without requiring separated point names. -/
theorem packet_zero (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    {u : ι → X → Prop} (h : H u a) (az : SameRow Q a o) : H u o := by
  refine sum (fun _ F => ∀ a, F u a → SameRow Q a o → F u o)
    (fun _ _ _ => rfl) ?_ a h az
  rintro _ _ _ _ _ _ ⟨p,q,hp,hq,pq⟩ eq
  exact ⟨p,q,hp,hq,(ag_rows w am_refl am_refl eq).mp pq⟩

end

/-! ## RHPointLawTests -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l m p q r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A single projection of two inputs, using (4) and (5). -/
def JointProjection (Q : X → X → Prop) (x y a b : X) : Prop :=
  ∃ e f i k, Q e e ∧ Q f i ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
    Q k e ∧ Contact.Agree Q f x y ∧ Contact.A Q e a ∧ Contact.A Q e b ∧
    Contact.Agree Q k x a ∧ Contact.Agree Q k y b

/-- Two pairs are read from a common pair, with the final reading
    also obtained from x,y. All intermediate variables are points. -/
def ThreeProjections (Q : X → X → Prop) (o d x y : X) : Prop :=
  ∃ b v a z, JointProjection Q b v o d ∧ JointProjection Q b v a z ∧
    JointProjection Q x y a z

/-- Compare by paths that return the contact table exactly. -/
def ReturnMatch (Q : X → X → Prop) (e x y u v : X) : Prop :=
  ∀ p q, PathReturn Q e p q → ∀ i j,
    ContactPath Q e p x i → ContactPath Q e p u j → (Q i y ↔ Q j v)

theorem pointlaw_edge (h : JointProjection Q x y a b) : PairLink Q x y a b := by
  obtain ⟨e,f,i,k,ee,fi,off,ke,xy,ea,eb,xa,yb⟩ := h
  exact recenter_local ee (transit_edge fi off ke xy ea eb xa yb)

theorem pointlaw_link (h : ThreeProjections Q o d x y) : PairLink Q o d x y := by
  obtain ⟨_,_,_,_,l,m,r⟩ := h
  exact recenter_join (recenter_rev (pointlaw_edge l))
    (recenter_join (pointlaw_edge m) (recenter_rev (pointlaw_edge r)))

theorem pointlaw_stable (link : PairLink Q x y u v)
    (stable : ∀ i j b c, JointProjection Q i j b c →
      (ThreeProjections Q o d i j ↔ ThreeProjections Q o d b c)) :
    ThreeProjections Q o d x y ↔ ThreeProjections Q o d u v :=
  link (ThreeProjections Q o d) (fun e ee f i fi off k r s a b ke rs ea eb ra sb =>
    stable r s a b ⟨e,f,i,k,ee,fi,off,ke,rs,ea,eb,ra,sb⟩)

end

/-! ## RHPointLawPaths -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f i j p q r u v x y : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- Coverage at the reference follows from *any* one return. -/
theorem pointlaw_cover (h : PathReturn Q e p q) (x : X) : ContactPath Q e e x x := by
  obtain ⟨_,_,xu,_⟩ := h.1 x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl xu

/-- Every paired change is represented at any covered reference. -/
theorem pointlaw_paths (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x) (pair : Contact.Paired Q H G) :
    ∃ p q, PathReturn Q e p q ∧ (∀ x i, H x i → ContactPath Q e p x i) ∧
      ∀ y j, G y j → ContactPath Q e q y j := by
  obtain ⟨p,ep⟩ := pair.1.1 e
  obtain ⟨q,eq⟩ := pair.2.1.1 e
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp pair))
  exact ⟨p,q,incidence_return.mpr (incidence_pair sym cover pair ep eq),
    fun x _ xi => incidence_lift pair ep xi (cover x),
    fun y _ yj => incidence_lift swap eq yj (cover y)⟩

theorem pointlaw_match (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x) :
    ReturnMatch Q e x y u v ↔ Contact.Match Q x y u v := by
  constructor
  · intro h H G pair i j xi uj
    obtain ⟨p,q,r,f,_⟩ := pointlaw_paths sym cover pair
    exact h p q r i j (f x i xi) (f u j uj)
  exact fun h _ _ r => h _ _ (incidence_return.mp r)

end

/-! ## RHPointLawReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k l p q r t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Substitute the entering link. None of the observations made
    at the returned endpoint needs to change. -/
theorem pointlaw_entry (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (link : PairLink Q r k r y) (kt : Q k t) : Q y t := by
  obtain ⟨o,d,z,a,u,blank,stable,left,rest⟩ := (h r k t k).mp kt
  exact (h r y t k).mpr
    ⟨o,d,z,a,u,blank,stable,(pointlaw_stable link stable).mp left,rest⟩

theorem pointlaw_row (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) (link : PairLink Q r k r y) :
    Contact.Row Q k y :=
  fun _ => ⟨pointlaw_entry h link,pointlaw_entry h (recenter_rev link)⟩

/-- Read a contact twice. Row equality changes the first argument
    of the second answer before we read the comparison backwards. -/
theorem pointlaw_symmetry (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    ∀ k t, Q k t → Q t k := by
  intro k t kt
  obtain ⟨_,_,z,_,_,_,_,l,r,tz,_⟩ := (h k k t k).mp kt
  have kz := pointlaw_row h (recenter_join (recenter_rev (pointlaw_link l)) (pointlaw_link r))
  obtain ⟨o,d,b,a,u,blank,stable,left,right,zb,rest⟩ := (h t t z t).mp tz
  exact (h t t k t).mpr ⟨o,d,b,a,u,blank,stable,left,right,(kz b).mpr zb,rest⟩

theorem pointlaw_reverse (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨pointlaw_symmetry h,recenter_split.mpr ⟨?_,?_⟩⟩
  · intro x y t yt
    obtain ⟨o,d,_,_,_,blank,_,left,_⟩ := (h x y t y).mp yt
    exact ⟨o,d,blank,recenter_rev (pointlaw_link left)⟩
  exact fun _ _ _ => pointlaw_row h

end

/-! ## RHPointLawRead -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l m p q r t u v x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- Recover a reading at k. The reported row a is not required
    to be the image of k. A positive test concerns x itself. -/
theorem pointlaw_read (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (kt : Q k t) (x : X) :
    ∃ a u, (∀ i, Contact.A Q i k → Contact.A Q i a) ∧
    (Origin Q a ∨ ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x) ∧
    (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q k y →
      H y i → G x j → Contact.Match Q i j y a) ∧
    ∀ v, Contact.Match Q u k k v → Contact.Match Q v u k a := by
  obtain ⟨_,_,z,a,u,_,_,l,r,_,along,e,p,q,ret,hit,all,back⟩ := (h k k t x).mp kt
  have kz := pointlaw_row h (recenter_join (recenter_rev (pointlaw_link l)) (pointlaw_link r))
  have sym := pointlaw_symmetry h
  have cover := pointlaw_cover ret
  have push (i : X) (ik : Contact.A Q i k) :=
    frame_direction.mpr (am_along (frame_direction.mp ik) kz)
  refine ⟨a,u,fun i ik => along i (push i ik),?_,?_,?_⟩
  · rcases hit with blank|⟨i,zi,ix⟩
    · exact .inl blank
    have pair := incidence_return.mp ret
    obtain ⟨j,kj⟩ := pair.1.1 k
    exact .inr ⟨_,_,j,pair,kj,(contactlaw_image pair kz kj zi x).mpr ix⟩
  · intro H G pair y i j ky yi xj
    obtain ⟨b,c,rev,f,g⟩ := pointlaw_paths sym cover pair
    exact (pointlaw_match sym cover).mp (all b c rev y i j
      (local_incidence (push y (local_incidence ky))) (f y i yi) (g x j xj))
  intro v m
  have uz : Contact.Match Q u z u k := raw_transpose sym (contactlaw_first (am_rev kz))
  have nz := raw_chain uz (raw_chain m (contactlaw_first kz))
  exact raw_chain ((pointlaw_match sym cover).mp
    (back v ((pointlaw_match sym cover).mpr nz))) (contactlaw_first (am_rev kz))

end

/-! ## RHPointLawDetection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k m p q r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Apply the equation at the live row x, using its own positive
    column. This obtains a contact inside any direction containing x. -/
theorem pointlaw_internal (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (xt : Q x t) (kx : Contact.A Q k x) :
    ∃ i, Contact.A Q k i ∧ Q x i := by
  obtain ⟨a,_,along,_,all,_⟩ := pointlaw_read h xt t
  have idp := repeat_paired.mpr (sc_refl Q)
  have m := all Eq Eq idp x x t (.inl am_refl) rfl rfl
  exact ⟨a,along k kx,(m Eq Eq idp x x rfl rfl).mp xt⟩

/-- An aligned input is blank or a returning comparison detects it.
    A blank report forces an aligned input itself to be blank. -/
theorem pointlaw_detect (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (kt : Q k t) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x := by
  obtain ⟨a,_,_,hit,all,_⟩ := pointlaw_read h kt x
  rcases hit with zero|live
  · left
    intro s xs
    obtain ⟨i,ki,xi⟩ := pointlaw_internal h xs kx
    exact zero i ((contactlaw_agree (pointlaw_symmetry h) all i ki).mp xi)
  exact .inr live

/-- Detect x at i, and then detect i at j. Both x and j contact i,
    and j is the image of k. Directional incidence identifies their rows. -/
theorem pointlaw_reach (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (kt : Q k t) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G, Contact.Paired Q H G ∧ H k x := by
  rcases pointlaw_detect h kt kx with zero|⟨_,_,i,p,ki,ix⟩
  · exact .inl zero
  have along := (p.1.2.2 ki k).mp (.inl am_refl)
  obtain ⟨_,_,j,q,kj,ji⟩ := (pointlaw_detect h kt along).resolve_left (fun z => z x ix)
  have xj := (q.1.2.2 kj x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp xj) (pointlaw_symmetry h _ _ ix) ji
  exact .inr ⟨_,_,reread_names q,j,kj,am_rev row⟩

end

/-! ## RHPointLawForward -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k p q r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Forward implication. The route and path tests recover the full
    contact equation before any solution or arithmetic is available. -/
theorem pointlaw_extract (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a := by
  have sym := pointlaw_symmetry h
  have ret := pointlaw_reverse h
  intro r k t x
  constructor
  · intro kt
    obtain ⟨o,d,blank,left⟩ := (recenter_split.mp (unitrow_reverse_iff.mp ret).2).1 r k t kt
    obtain ⟨a,u,along,_,all,back⟩ := pointlaw_read h kt x
    exact ⟨o,d,k,a,u,blank,left,recenter_rev left,sym _ _ kt,
      pointlaw_reach h kt (along k (.inl am_refl)),all,back⟩
  rintro ⟨o,d,z,_,_,blank,left,right,tz,_⟩
  exact sym _ _ ((ret r k t).mpr ⟨o,d,z,blank,left,right,sym _ _ tz⟩)

end

/-! ## RHPointLawThree -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i m p q t u v x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

/-- Three projections suffice. Read x at e as a. At a joint contact d,
    the second-axis b reads as a, while at e it reads as the blank.
    The same slide transports all three readings. -/
theorem pointlaw_three (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (de : Q d e) (df : Q d f)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ou : M o u) (xy : M x y) : ThreeProjections Q u o y x := by
  have run := ((raw_whole sym ee).mp whole).1
  have ff := (rot.1.edge fe fe).mpr ee
  have off (i : X) (ei : Contact.A Q e i) : ¬ Q f i :=
    hs_perp_line rot fe (frame_direction.mp ei)
  obtain ⟨a,ea,xa⟩ := raw_projection sym ee whole x
  obtain ⟨b,_,ab,silent⟩ := local_balance sym ee rot fe run de df ea
  obtain ⟨z,az⟩ := m.toParallel.total a
  obtain ⟨v,bv⟩ := m.toParallel.total b
  have stays {p q : X} (ep : Contact.A Q e p) (pq : M p q) : Contact.A Q e q :=
    (axis q).mp (fun i fi => (((frame_directional sym).mpr (m.along pq)) i fi).symm.trans
      ((axis p).mpr ep i fi))
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have bo : Contact.Agree Q e b o := (frame_directional sym).mpr (fun i ei =>
    ⟨fun h => (silent i ei h).elim,fun h => (zero i h).elim⟩)
  have ba : Contact.Agree Q d b a := fun i di => ((frame_directional sym).mpr ab i di).symm
  have side := (frame_directional sym).mpr (m.along bv)
  have flip {p q : X} (ag : Contact.Agree Q f p q) : Contact.Agree Q f q p :=
    fun i fi => (ag i fi).symm
  exact ⟨v,b,z,a,⟨e,f,f,e,ee,ff,off,ee,flip side,stays eo ou,eo,
    table_agree sym m ee bv ou bo,bo⟩,
    ⟨e,f,f,d,ee,ff,off,de,flip side,stays ea az,ea,table_agree sym m de bv az ba,ba⟩,
    ⟨e,f,f,e,ee,ff,off,ee,flip ((frame_directional sym).mpr (m.along xy)),
      stays ea az,ea,table_agree sym m ee xy az xa,xa⟩⟩

end

/-! ## RHPointLawBound -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k l m n p r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B R T : X → X → Prop}

/-- Reversing both pairs keeps the projections. -/
theorem pointlaw_flip (link : PairLink Q x y u v) : PairLink Q y x v u :=
  fun B stable => link (fun a b => B b a)
    (fun e ee f i fi off k r s a b ke rs ea eb ra sb =>
      stable e ee f i fi off k s r b a ke (fun t h => (rs t h).symm) eb ea sb ra)

/-- An increment is represented by a path of length three, even
    when the inputs are both off its axis. -/
theorem pointlaw_axis (sol : Q e e ∧ ∃ K L, rax_solution Q e K L)
    (blank : Origin Q z) (ea : Contact.A Q e a) (add : IntrinsicSum Q a x y) :
    ThreeProjections Q a z y x := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  obtain ⟨_,_,_,s⟩ := sol
  have dirs := contact_directions s ee
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,d,m,fd,de⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fd de
  have ff := (rot.1.edge fe fe).mpr ee
  have df := (m.2.2 fd f (.inl rfl)).mp ff
  have axis := local_polar sym ee whole rot fe both
  obtain ⟨_,n,za,xy⟩ := (axis_sum_iff dirs blank rot fe).mpr ⟨frame_direction.mp ea,add⟩
  exact pointlaw_three sym ee whole blank rot fe de df axis n za xy

theorem pointlaw_bounded (s : rax_solution Q e K L) (ee : Q e e) (zero : Origin Q o) :
    ThreeProjections Q d o x y ↔ PairLink Q d o x y := by
  refine ⟨pointlaw_link,?_⟩
  intro link
  have add := (recenter_sum s ee o d y x zero).mp (pointlaw_flip link)
  obtain ⟨a,aa,ad⟩ := recenter_axis s ee d
  exact pointlaw_axis ⟨aa,(act_loop s ee).mpr aa⟩ zero ad add

/-- In the solution the stability test follows for every blank
    and increment. Only this direction of the equivalence uses addition. -/
theorem pointlaw_invariant (s : rax_solution Q e K L) (ee : Q e e) (zero : Origin Q o)
    (edge : JointProjection Q x y a b) :
    ThreeProjections Q d o x y ↔ ThreeProjections Q d o a b := by
  have l := pointlaw_edge edge
  exact (pointlaw_bounded s ee zero).trans
    ((Iff.intro (fun p => recenter_join p l) (fun p => recenter_join p (recenter_rev l))).trans
      (pointlaw_bounded s ee zero).symm)

end

/-! ## RHPolarReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y i j k z o e a b d t h : X}

/-- Exact comparison for every table, with the same entry equations
    and only the existence of a contact decided in each row. -/
theorem polar_return_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :=
  ⟨polar_reverse,fun h => polar_forward h.1 h.2⟩

end

/-! ## RHPolarLocal -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y i j k z o e a d t h : X}

/-- The original test and the restriction to squares of unit axes
    accept exactly the same tables. -/
theorem polar_local_iff :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ↔
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :=
  ⟨fun h => polar_return_iff.mpr (polar_local h),
    fun h => polar_extend (polar_reverse h).1 (polar_reverse h).2⟩

end

/-! ## RHRecenterReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a k s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A : X → X → Prop}

/-- Every ordered pair can be replayed at any start, with all
    and only names of one output row. -/
theorem recenter_replay (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  intro x y u
  obtain ⟨a,xa⟩ := g.reversible.onto x y
  obtain ⟨v,av⟩ := g.reversible.toProbeSum.total a u
  have first := an_swap w xa
  refine ⟨v,(recenter_difference s ee x y u v).mpr ⟨a,first,av⟩,?_⟩
  intro z
  exact ⟨fun h => g.single ((recenter_measure s ee h a).mp first) av,
    fun row => (recenter_difference s ee x y u z).mpr
      ⟨a,first,(ag_rows w am_refl am_refl (am_rev row)).mp av⟩⟩

/-- Point recognition recovered at every base point. -/
theorem recenter_box (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k :=
  fun _ x k => (recenter_row s ee).trans ((cancel_criterion.mp ⟨ee,K,L,s⟩).1 k x)

end

/-! ## RHSpectralCount -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o a b c d i j s t : X}
variable {h : X}
variable {B : X × X} {S : X × X × X}
variable {ι : Type} {H : (ι → X → Prop) → X → Prop}
variable {κ : Type} {J : κ → Prop} {G : (κ → X → Prop) → X → Prop}
variable {α : κ}
variable {S : κ → Prop}

/-- Finite search is constructive. Equality is needed only on the
    enumerated labels, where bi_cases supplies it. -/
theorem spectral_find (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i) :
    (∃ i, J i ∧ S i) ∨ ∀ i, J i → ¬ S i := by
  refine enum (fun B _ => (∀ i, B i → S i ∨ ¬ S i) →
    (∃ i, B i ∧ S i) ∨ ∀ i, B i → ¬ S i) (fun _ => .inr (fun _ h => h.elim)) ?_ test
  intro B H i ih _ dec
  rcases ih (fun j hj => dec j (.inl hj)) with ⟨j,hj,t⟩|no
  · exact .inl ⟨j,.inl hj,t⟩
  rcases dec i (.inr rfl) with hit|gone
  · exact .inl ⟨i,.inr rfl,hit⟩
  right
  rintro j (hj|rfl)
  · exact no j hj
  exact gone

theorem spectral_skip (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i) (ha : J α) :
    ∀ i, J i → (S i ∧ α ≠ i) ∨ ¬ (S i ∧ α ≠ i) := by
  intro i hi
  rcases test i hi with s|ns
  · rcases bi_cases enum ha hi with eq|ne
    · exact .inr (fun h => h.2 eq)
    exact .inl ⟨s,ne⟩
  exact .inr (fun h => ns h.1)

theorem spectral_cover_one (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i)
    (exclude : ∀ {a b}, (J a ∧ S a) → (J b ∧ S b) →
      a ≠ b → False) :
    (∀ i, J i → ¬ (S i)) ∨
    ∃ a, (J a ∧ (S a)) ∧
      ∀ i, J i → (S i) → a = i := by
  rcases spectral_find enum test with ⟨a,ha⟩|no
  · right
    refine ⟨a,ha,?_⟩
    intro i hi si
    exact (bi_cases enum ha.1 hi).resolve_right (exclude ha ⟨hi,si⟩)
  exact .inl no

theorem spectral_cover_two (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i)
    (exclude : ∀ {a b c}, (J a ∧ S a) → (J b ∧ S b) → (J c ∧ S c) →
      a ≠ b → a ≠ c → b ≠ c → False) :
    (∀ i, J i → ¬ (S i)) ∨
    ∃ a b, (J a ∧ (S a)) ∧ (J b ∧ (S b)) ∧
      ∀ i, J i → (S i) → a = i ∨ b = i := by
  rcases spectral_find enum test with ⟨a,ha⟩|no
  · right
    rcases spectral_find enum (spectral_skip enum test ha.1) with ⟨b,hb,sb,ab⟩|rest
    · refine ⟨a,b,ha,⟨hb,sb⟩,?_⟩
      intro i hi si
      rcases bi_cases enum ha.1 hi with eq|ai
      · exact .inl eq
      exact .inr ((bi_cases enum hb hi).resolve_right (exclude ha ⟨hb,sb⟩ ⟨hi,si⟩ ab ai))
    exact ⟨a,a,ha,ha,fun i hi si =>
      .inl ((bi_cases enum ha.1 hi).resolve_right (fun ai => rest i hi ⟨si,ai⟩))⟩
  exact .inl no

theorem spectral_cover_three (enum : IndexSum Q o J G)
    (test : ∀ i, J i → S i ∨ ¬ S i)
    (exclude : ∀ {a b c d}, (J a ∧ S a) → (J b ∧ S b) → (J c ∧ S c) → (J d ∧ S d) →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False) :
    (∀ i, J i → ¬ (S i)) ∨
    ∃ a b c, (J a ∧ (S a)) ∧ (J b ∧ (S b)) ∧ (J c ∧ (S c)) ∧
      ∀ i, J i → (S i) → a = i ∨ b = i ∨ c = i := by
  rcases spectral_find enum test with ⟨a,ha⟩|no
  · right
    have next := spectral_skip enum test ha.1
    rcases spectral_find enum next with ⟨b,hb,sb,ab⟩|rest
    · rcases spectral_find enum (spectral_skip enum next hb) with ⟨c,hc,⟨sc,ac⟩,bc⟩|last
      · refine ⟨a,b,c,ha,⟨hb,sb⟩,⟨hc,sc⟩,?_⟩
        intro i hi si
        rcases bi_cases enum ha.1 hi with eq|ai
        · exact .inl eq
        rcases bi_cases enum hb hi with eq|bi
        · exact .inr (.inl eq)
        exact .inr (.inr ((bi_cases enum hc hi).resolve_right
          (exclude ha ⟨hb,sb⟩ ⟨hc,sc⟩ ⟨hi,si⟩ ab ac ai bc bi)))
      refine ⟨a,b,b,ha,⟨hb,sb⟩,⟨hb,sb⟩,?_⟩
      intro i hi si
      rcases bi_cases enum ha.1 hi with eq|ai
      · exact .inl eq
      exact .inr (.inl ((bi_cases enum hb hi).resolve_right (fun bi => last i hi ⟨⟨si,ai⟩,bi⟩)))
    exact ⟨a,a,a,ha,ha,ha,fun i hi si =>
      .inl ((bi_cases enum ha.1 hi).resolve_right (fun ai => rest i hi ⟨si,ai⟩))⟩
  exact .inl no

end

/-! ## RHSpectralEntry -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c i j l m r s t u w x y z : X}
variable {g h : X} {sign : Bool}
variable {A B C U V W : X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X}

/-- A Gram entry in the manuscript convention. The compact sign keeps
    the homogeneous pairing. The interior sign negates the entire pairing,
    so the scalar coordinate contributes the single negative direction. -/
def GramEntry (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (z : X) :=
  ∃ t, hs_form Q e o sign A B t ∧ hs_sign Q o sign t z

/-- One row times the input column. The input coefficient multiplies the
    entry with the probing vector in the first slot. -/
def GramRead (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (u : ι → X) (B : X × X) (t : X) :=
  H (fun j z => ∃ r, GramEntry Q e o sign B (Y j) r ∧ am_mul Q e o (u j) r z) t

/-- Eigenvalue and nonzero vector. Each row has to give the corresponding
    entry of the scalar multiple. No eigenbasis or reality is required. -/
def GramEigen (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (I : ι → Prop) (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (c : X) (u : ι → X) :=
  (∀ i, I i → Aligned Q e (u i)) ∧ (¬ ∀ i, I i → SameRow Q (u i) o) ∧
  ∀ i, I i → ∃ t, GramRead Q e o sign H Y u (Y i) t ∧ am_mul Q e o c (u i) t

theorem spectral_entry (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) :
    ∃ t, GramEntry Q e o sign A B t := by
  obtain ⟨r,h⟩ := hs_total w sign ra rb A.2 B.2
  obtain ⟨t,rt⟩ := hs_sign_total w sign r
  exact ⟨t,r,h,rt⟩

theorem spectral_axis (w : rw_marked Q e o f M D P)
    (a : GramEntry Q e o sign A B x) : Aligned Q e x := by
  obtain ⟨_,h,r⟩ := a
  exact hs_sign_axis w (hs_axis w h) r

theorem spectral_unique (w : rw_marked Q e o f M D P)
    (x₁ : GramEntry Q e o sign A B x) (x₂ : GramEntry Q e o sign A B y) :
    SameRow Q x y := by
  obtain ⟨_,h,r⟩ := x₁
  obtain ⟨_,g,s⟩ := x₂
  exact hs_sign_unique w r s (hs_unique w h g)

theorem spectral_adjoint (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (ba : GramEntry Q e o sign B A y) :
    am_star Q e o x y := by
  obtain ⟨_,h,r⟩ := ab
  obtain ⟨_,g,s⟩ := ba
  exact hs_sign_star w (hs_adjoint w h g) r s

theorem spectral_zero (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (z : SameRow Q x o) :
    hs_form Q e o sign A B o := by
  obtain ⟨_,h,r⟩ := ab
  exact (hs_zero w h).mp ((hs_sign_zero w r).mp z)

theorem spectral_scale (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (lm : am_star Q e o l m)
    (lb : am_mul Q e o l B.1 C.1) (ly : am_mul Q e o l B.2 C.2)
    (mx : am_mul Q e o m x y) : GramEntry Q e o sign A C y := by
  obtain ⟨r,h,s⟩ := ab
  obtain ⟨z,mr,_⟩ := am_total w (ad_axis w mx) r
  exact ⟨z,hs_second w h lm lb ly mr,hs_sign_scale w s mr mx⟩

theorem spectral_add (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (ac : GramEntry Q e o sign A C y)
    (bc : IntrinsicSum Q B.1 C.1 U.1) (uv : IntrinsicSum Q B.2 C.2 U.2)
    (xy : IntrinsicSum Q x y z) : GramEntry Q e o sign A U z := by
  obtain ⟨_,h,s⟩ := ab
  obtain ⟨_,g,t⟩ := ac
  obtain ⟨r,sum,sgn⟩ := hp_sign_sum w (hs_reverse_sign w s) (hs_reverse_sign w t) xy
  exact ⟨r,hs_add_right (U:=B) (V:=C) (W:=U) w h g bc uv sum,sgn⟩

end

/-! ## RHSpectralFourth -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k l p q w : X}
variable {h : X} {sign : Bool}
variable {A B C U : X × X}

/-- Three orthogonal homogeneous vectors of nonzero norm span the
    carrier. A fourth vector orthogonal to them has zero norm, even
    without a chosen basis for any operator on the packet. -/
theorem spectral_fourth (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A i) (bb : hs_form Q e o sign B B j)
    (cc : hs_form Q e o sign C C k)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (au : hs_form Q e o sign A U o) (bu : hs_form Q e o sign B U o)
    (cu : hs_form Q e o sign C U o) : hs_form Q e o sign U U o := by
  have frame : hs_frame Q e o sign A B C :=
    ⟨fun h => ni (hs_unique w aa h),fun h => nj (hs_unique w bb h),
      fun h => nk (hs_unique w cc h),ab,ac,bc⟩
  obtain ⟨p,q⟩ := hs_frame_zero (U:=U) w frame (hs_swap w au am_star_zero)
    (hs_swap w bu am_star_zero) (hs_swap w cu am_star_zero)
  have ru := (hs_args w au).2
  obtain ⟨_,h⟩ := hs_total w sign ru ru U.2 U.2
  exact hs_first w h (am_move w am_zero_left am_refl am_refl (am_rev p))
    (am_move w am_zero_left am_refl am_refl (am_rev q)) am_zero_left

theorem spectral_four (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o sign A A i) (bb : GramEntry Q e o sign B B j)
    (cc : GramEntry Q e o sign C C k) (uu : GramEntry Q e o sign U U l)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o) (au : hs_form Q e o sign A U o)
    (bu : hs_form Q e o sign B U o) (cu : hs_form Q e o sign C U o) :
    SameRow Q l o := by
  obtain ⟨_,xx,xi⟩ := aa
  obtain ⟨_,yy,yj⟩ := bb
  obtain ⟨_,zz,zk⟩ := cc
  obtain ⟨_,vu,vl⟩ := uu
  exact (hs_sign_zero w vl).mpr ((hs_zero w vu).mpr (spectral_fourth w xx yy zz ab ac bc
    (fun h => ni ((hs_sign_zero w xi).mpr h)) (fun h => nj ((hs_sign_zero w yj).mpr h))
    (fun h => nk ((hs_sign_zero w zk).mpr h)) au bu cu))

end

/-! ## RHSpectralLift -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i j k m p q r t u v w x y : X}
variable {h : X} {sign : Bool}
variable {A B C U : X × X} {S : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ : ι → X}

theorem spectral_read (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rb : Aligned Q e B.1) (sign : Bool) :
    ∃ t, GramRead Q e o sign H Y u₁ B t := by
  unfold GramRead
  refine index_total w sum ?_
  intro i hi
  obtain ⟨r,br⟩ := spectral_entry (B:=Y i) w sign rb (ry i hi)
  obtain ⟨t,mt,_⟩ := am_total w (ru i hi) r
  exact ⟨t,r,br,mt⟩

/-- A single vector A = sum conjugate(u_j) Y_j serves every probe B.
    Conjugating here puts the entries in the order N_ij u_j. -/
theorem spectral_lift (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (sign : Bool) :
    ∃ A : X × X, Aligned Q e A.1 ∧ ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign H Y u₁ B t → GramEntry Q e o sign B A t := by
  refine sum (fun S F => (∀ i, S i → Aligned Q e (Y i).1) →
    (∀ i, S i → Aligned Q e (u₁ i)) →
    ∃ A : X × X, Aligned Q e A.1 ∧ ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign F Y u₁ B t → GramEntry Q e o sign B A t) ?_ ?_ ry ru
  · refine fun _ _ => ⟨(o,o),am_null w,?_⟩
    intro B rb t h
    change t = o at h
    subst t
    obtain ⟨_,bb⟩ := spectral_entry (A:=B) (B:=B) w sign rb rb
    exact spectral_scale (C:=(o,o)) w bb am_star_zero am_zero_left am_zero_left am_zero_left
  intro S F i ih _ axes input
  obtain ⟨A,ra,read⟩ := ih (fun j hj => axes j (.inl hj)) (fun j hj => input j (.inl hj))
  obtain ⟨k,rk,uk,_⟩ := am_star_total w (input i (.inr rfl))
  obtain ⟨a,ka,_⟩ := am_total w rk (Y i).1
  obtain ⟨b,kb,_⟩ := am_total w rk (Y i).2
  obtain ⟨p,ap⟩ := (an_group w).reversible.toProbeSum.total A.1 a
  obtain ⟨q,bq⟩ := (an_group w).reversible.toProbeSum.total A.2 b
  refine ⟨(p,q),an_sum_axis w ra (am_closed w ka (axes i (.inr rfl))) ap,?_⟩
  rintro B rb t ⟨x,y,hx,⟨_,edge,m⟩,xy⟩
  exact spectral_add (C:=(a,b)) (U:=(p,q)) w (read B rb x hx)
    (spectral_scale (C:=(a,b)) w edge (am_star_rev w uk) ka kb m) ap bq xy

/-- Pass from relational entries to a named matrix whenever names
    are available. The matrix is Hermitian in both sign conventions. -/
theorem spectral_matrix (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (entry : ∀ i j, I i → I j → GramEntry Q e o sign (Y i) (Y j) (N i j)) :
    HermitianEntries Q e o I N ∧
    ∀ u v, IndexAction Q e o I H N u v ↔ ∀ i, I i → GramRead Q e o sign H Y u (Y i) (v i) := by
  refine ⟨fun i j hi hj => spectral_adjoint w (entry i j hi hj) (entry j i hj hi),?_⟩
  intro u v
  constructor
  · intro act i hi
    exact index_map sum (act i hi) (fun j _ hj m => ⟨N i j,entry i j hi hj,m⟩)
  intro act i hi
  refine index_map sum (act i hi) ?_
  rintro j _ hj ⟨a,ij,m⟩
  exact am_move w m am_refl (spectral_unique w ij (entry i j hi hj)) am_refl

end

/-! ## RHSpectralMixed -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i r s t u v w x y z : X}
variable {h : X} {sign : Bool}
variable {A B C : X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {u₁ u₂ : ι → X}

/-- The operator pairing ⟨Tu,v⟩. In particular u=v gives the
    quadratic form without selecting a named vector Tu. -/
def GramMixed (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (u v : ι → X) (z : X) :=
  H (fun i a => ∃ r b, GramRead Q e o sign H Y u (Y i) r ∧
    am_star Q e o (v i) b ∧ am_mul Q e o r b a) z

theorem spectral_swap (w : rw_marked Q e o f M D P)
    (entry : GramEntry Q e o sign A B t) (tz : am_star Q e o t z) :
    GramEntry Q e o sign B A z := by
  obtain ⟨x,h,s⟩ := entry
  obtain ⟨y,sy⟩ := hs_sign_total w sign z
  exact ⟨y,hs_swap w h (hs_sign_star w tz (hs_reverse_sign w s) sy),hs_reverse_sign w sy⟩

/-- Both lifts are independent of the second input. They represent
    the full operator pairing, with their order reversed. -/
theorem spectral_mixed (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ra : Aligned Q e A.1) (read : ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign H Y u₁ B t → GramEntry Q e o sign B A t)
    (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (other : ∀ C : X × X, Aligned Q e C.1 →
      ∀ t, GramRead Q e o sign H Y u₂ C t → GramEntry Q e o sign C B t)
    (mix : GramMixed Q e o sign H Y u₁ u₂ z) : GramEntry Q e o sign B A z := by
  obtain ⟨t,vt⟩ := spectral_read (B:=A) w sum ry rv ra sign
  refine spectral_swap w (other A ra t vt) ?_
  unfold GramRead at vt
  unfold GramMixed at mix
  refine index_sum_star w sum vt mix ?_
  rintro i _ _ hi ⟨_,ai,va⟩ ⟨r,b,ir,vb,rb⟩
  exact ac_star_product w vb (spectral_adjoint w ai (read (Y i) (ry i hi) r ir))
    va (aq_comm w rb (am_star_axis w (am_star_rev w vb)))

theorem spectral_selfadjoint (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (uv : GramMixed Q e o sign H Y u₁ u₂ x) (vu : GramMixed Q e o sign H Y u₂ u₁ y) :
    am_star Q e o x y := by
  obtain ⟨_,ra,left⟩ := spectral_lift w sum ry ru sign
  obtain ⟨_,rb,right⟩ := spectral_lift w sum ry rv sign
  exact spectral_adjoint w (spectral_mixed w sum ry ra left rv right uv)
    (spectral_mixed w sum ry rb right ru left vu)

end

/-! ## RHSpectralEigen -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i m r t u v w x y z : X}
variable {sign : Bool}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {u₁ u₂ : ι → X}

/-- For any eigenvector, the finite sum of squares is strictly
    positive. This also rules out eigenvectors on the empty packet. -/
theorem spectral_norm (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (eig : GramEigen Q e o sign I H Y c u₁) :
    ∃ d, IndexPair Q e o H u₁ u₁ d ∧ ro_positive Q e o d ∧ (∃ i, I i) ∧ Aligned Q e c := by
  obtain ⟨d,pair⟩ := index_pair_total w sum eig.1 eig.1
  obtain ⟨sq,zero⟩ := index_pair_diag w sum pair
  have nd : ¬ SameRow Q d o := fun r => eig.2.1 (zero.mp r)
  have total := pair
  unfold IndexPair at total
  obtain ⟨i,hi⟩ := index_live_label sum total nd
  obtain ⟨_,_,mul⟩ := eig.2.2 i hi
  exact ⟨d,pair,⟨sq,nd⟩,⟨i,hi⟩,ad_axis w mul⟩

theorem spectral_eigen_scale (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (eig : GramEigen Q e o sign I H Y c u₁) (pair : IndexPair Q e o H u₁ u₂ d)
    (cd : am_mul Q e o c d t) : GramMixed Q e o sign H Y u₁ u₂ t := by
  obtain ⟨_,_,_,⟨_,hi⟩,_⟩ := spectral_norm w sum eig
  unfold IndexPair at pair
  unfold GramMixed
  refine bi_sum_scale w sum hi pair cd ?_
  rintro i _ _ hj ⟨b,vb,ub⟩ m
  obtain ⟨a,read,ci⟩ := eig.2.2 i hj
  exact ⟨a,b,read,vb,am_compose w ci ub m⟩

/-- Cancelling a positive squared norm proves reality for both signs. -/
theorem spectral_eigen (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o sign I H Y c u₁) :
    am_star Q e o c c ∧
    ∃ d t, IndexPair Q e o H u₁ u₁ d ∧ ro_positive Q e o d ∧
      am_mul Q e o c d t ∧ GramMixed Q e o sign H Y u₁ u₁ t := by
  obtain ⟨d,pair,pos,_,rc⟩ := spectral_norm w sum eig
  obtain ⟨t,m,_⟩ := am_total w rc d
  have mix := spectral_eigen_scale w sum eig pair m
  refine ⟨?_,d,t,pair,pos,m,mix⟩
  have st := ro_self w pos.1
  have rd := am_star_axis w st
  obtain ⟨b,rb,cb,_⟩ := am_star_total w rc
  obtain ⟨_,bd,_⟩ := am_total w rb d
  have eq := am_star_congr w (ac_star_product w cb st m bd)
    (spectral_selfadjoint w sum ry eig.1 eig.1 mix mix) am_refl
  exact am_star_move w cb am_refl ((am_cancel w pos.2 (aq_comm w bd rd) (aq_comm w m rd)).mpr eq)

theorem spectral_inner_swap (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (uv : IndexPair Q e o H u₁ u₂ a) (vu : IndexPair Q e o H u₂ u₁ b) :
    am_star Q e o a b := by
  unfold IndexPair at uv vu
  refine index_sum_star w sum uv vu ?_
  rintro i _ _ _ ⟨_,v,z⟩ ⟨_,u,t⟩
  exact ac_star_product w u (am_star_rev w v) z (aq_comm w t (am_star_axis w (am_star_rev w u)))

theorem spectral_orthogonal (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o sign I H Y c u₁) (other : GramEigen Q e o sign I H Y b u₂)
    (ne : ¬ SameRow Q c b) : IndexPair Q e o H u₁ u₂ o := by
  obtain ⟨x,uv⟩ := index_pair_total w sum eig.1 other.1
  obtain ⟨y,vu⟩ := index_pair_total w sum other.1 eig.1
  rcases hs_row_cases w x o with z|nz
  · unfold IndexPair at uv ⊢
    exact packet_zero w sum uv z
  have cc := (spectral_eigen w sum ry eig).1
  have bb := (spectral_eigen w sum ry other).1
  have xy := spectral_inner_swap w sum uv vu
  obtain ⟨_,cx,_⟩ := am_total w (am_star_axis w cc) x
  obtain ⟨_,by',_⟩ := am_total w (am_star_axis w bb) y
  obtain ⟨_,bx,_⟩ := am_total w (am_star_axis w bb) x
  have adj := spectral_selfadjoint w sum ry other.1 eig.1
    (spectral_eigen_scale w sum other vu by') (spectral_eigen_scale w sum eig uv cx)
  have eq := am_star_congr w adj (ac_star_product w bb (am_star_rev w xy) by' bx) am_refl
  have rx := am_star_axis w xy
  exact (ne ((am_cancel w nz (aq_comm w cx rx) (aq_comm w bx rx)).mpr eq)).elim

end

/-! ## RHSpectralChain -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i k r s t w x y z : X}
variable {g : X} {sign : Bool}
variable {R : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {u₁ u₂ : ι → X}

/-- There is no nontrivial Jordan chain at any eigenvalue, including
    zero. Pairing (T-c)v=u against u would force its norm to vanish. -/
theorem spectral_chain (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o sign I H Y c u₁)
    (rv : ∀ i, I i → Aligned Q e (u₂ i)) :
    ¬ ∀ i, I i → ∃ b r, am_mul Q e o c (u₂ i) b ∧
      GramRead Q e o sign H Y u₂ (Y i) r ∧ IntrinsicSum Q b (u₁ i) r := by
  intro chain
  obtain ⟨d,diag,pos,⟨_,hi⟩,rc⟩ := spectral_norm w sum eig
  have real := (spectral_eigen w sum ry eig).1
  obtain ⟨x,vu⟩ := index_pair_total w sum rv eig.1
  obtain ⟨y,uv⟩ := index_pair_total w sum eig.1 rv
  obtain ⟨z,cx,_⟩ := am_total w rc x
  obtain ⟨s,cy,_⟩ := am_total w rc y
  have g := an_group w
  obtain ⟨t,add⟩ := g.reversible.toProbeSum.total z d
  let R (i : ι) (a : X) := ∃ b r k, GramRead Q e o sign H Y u₂ (Y i) r ∧
    IntrinsicSum Q b (u₁ i) r ∧ am_star Q e o (u₁ i) k ∧ am_mul Q e o b k a
  have scaled : H R z := by
    unfold IndexPair at vu
    refine bi_sum_scale w sum hi vu cx ?_
    rintro i _ _ hj ⟨k,uk,vk⟩ cr
    obtain ⟨b,r,cb,vr,br⟩ := chain i hj
    exact ⟨b,r,k,vr,br,uk,am_compose w cb vk cr⟩
  have mixed : GramMixed Q e o sign H Y u₂ u₁ t := by
    unfold IndexPair at diag
    unfold GramMixed
    refine index_map sum (bi_sum_add w sum hi scaled diag add) ?_
    rintro i _ hj ⟨_,_,⟨b,r,k,vr,br,uk,bk⟩,⟨_,ul,um⟩,total⟩
    have right := am_move w um am_refl (am_star_congr w ul uk am_refl) am_refl
    obtain ⟨_,_,lift⟩ := spectral_lift w sum ry rv sign
    have rr := spectral_axis w (lift (Y i) (ry i hj) r vr)
    obtain ⟨_,rk,_⟩ := am_total w rr k
    exact ⟨r,k,vr,uk,am_move w rk am_refl am_refl (g.single (ad_right w g br bk right rk) total)⟩
  have adj := spectral_selfadjoint w sum ry eig.1 rv (spectral_eigen_scale w sum eig uv cy) mixed
  have tz := am_star_congr w adj (ac_star_product w real (spectral_inner_swap w sum uv vu) cy cx) am_refl
  exact pos.2 (g.cancel add (g.reversible.toProbeSum.zero (ra_origin w) z).2 tz)

end

/-! ## RHSpectralNamed -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i r s t u v w x y z : X}
variable {g h : X} {sign : Bool}
variable {A B : X × X}

/-- Undo the sign on an arbitrary homogeneous matrix entry. -/
theorem spectral_signed (w : rw_marked Q e o f M D P) :
    hs_form Q e o sign A B x ↔ ∃ r, GramEntry Q e o sign A B r ∧ hs_sign Q o sign r x := by
  constructor
  · intro h
    obtain ⟨r,s⟩ := hs_sign_total w sign x
    exact ⟨r,⟨x,h,s⟩,hs_reverse_sign w s⟩
  rintro ⟨_,⟨_,h,r⟩,s⟩
  have eq := hs_sign_unique w (hs_reverse_sign w r) s am_refl
  obtain ⟨i,u,v,t,bi,ai,xy,vt,ut⟩ := h
  exact ⟨i,u,v,t,bi,ai,xy,vt,(ag_rows w am_refl am_refl eq).mp ut⟩

/-- Both cubic graphs are read from the same Gram entries on which the
    finite spectral bounds hold. Negate the manuscript interior entry
    before taking its cube, then apply the original pole convention. -/
theorem spectral_faces (w : rw_marked Q e o f M D P) :
    (∀ x y z, PathCompact Q e x y z ↔
      PacketCubic Q e o (GramEntry Q e o true) (e,x) (e,y) z) ∧
    ∀ x y z, PathPartner Q e x y z ↔ ∃ r a t,
      GramEntry Q e o false (e,x) (e,y) r ∧ IntrinsicSum Q r a o ∧
      hs_cube Q e o a t ∧ ac_recip Q e o t z := by
  constructor
  · intro x y z
    apply ((incidence_compact w).trans (hs_compact w)).trans
    constructor
    · rintro ⟨r,h,cube⟩
      exact ⟨r,⟨r,h,am_refl⟩,cube⟩
    rintro ⟨r,h,cube⟩
    exact ⟨r,(spectral_signed (A:=(e,x)) (B:=(e,y)) (sign:=true) w).mpr ⟨r,h,am_refl⟩,cube⟩
  intro x y z
  apply ((incidence_partner w).trans (hs_partner w)).trans
  constructor
  · rintro ⟨a,t,h,cube,inv⟩
    obtain ⟨r,g,s⟩ := (spectral_signed (A:=(e,x)) (B:=(e,y)) (sign:=false) w).mp h
    exact ⟨r,a,t,g,s,cube,inv⟩
  rintro ⟨r,a,t,g,s,cube,inv⟩
  exact ⟨a,t,(spectral_signed (A:=(e,x)) (B:=(e,y)) (sign:=false) w).mpr ⟨r,g,s⟩,cube,inv⟩

end

/-! ## RHSpectralCoordinates -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k p q r s t u w x y z : X}
variable {sign : Bool}
variable {A B U V : X × X}

/-- The three readings really are independent. Every scalar triple is
    attained in both signatures and determines its homogeneous argument
    up to equality of rows. -/
theorem spectral_coordinates (w : rw_marked Q e o f M D P) (sign : Bool) :
    ∀ i j k, Aligned Q e i → Aligned Q e j → Aligned Q e k →
    ∃ A : X × X, Aligned Q e A.1 ∧ GramEntry Q e o sign (e,o) A i ∧
      GramEntry Q e o sign (o,e) A j ∧ GramEntry Q e o sign (o,f) A k ∧
      ∀ B, GramEntry Q e o sign (e,o) B i → GramEntry Q e o sign (o,e) B j →
        GramEntry Q e o sign (o,f) B k → SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 := by
  intro i j k ri rj rk
  obtain ⟨x,ix⟩ := hs_sign_total w sign i
  obtain ⟨y,jy⟩ := hs_sign_total w sign j
  obtain ⟨z,kz⟩ := hs_sign_total w sign k
  obtain ⟨A,ra,p,q,r⟩ := hs_basis_solve w sign
    (hs_sign_axis w ri ix) (hs_sign_axis w rj jy) (hs_sign_axis w rk kz)
  refine ⟨A,ra,⟨x,p,hs_reverse_sign w ix⟩,⟨y,q,hs_reverse_sign w jy⟩,
    ⟨z,r,hs_reverse_sign w kz⟩,?_⟩
  intro B bi bj bk
  have s := (spectral_signed (A:=(e,o)) (B:=B) (sign:=sign) w).mpr ⟨i,bi,ix⟩
  have t := (spectral_signed (A:=(o,e)) (B:=B) (sign:=sign) w).mpr ⟨j,bj,jy⟩
  have u := (spectral_signed (A:=(o,f)) (B:=B) (sign:=sign) w).mpr ⟨k,bk,kz⟩
  obtain ⟨_,_,xm,_⟩ := am_star_total w (hs_axis w p)
  obtain ⟨_,_,yn,_⟩ := am_star_total w (hs_axis w q)
  obtain ⟨_,_,zl,_⟩ := am_star_total w (hs_axis w r)
  exact hs_frame_compare (U:=A) (V:=B) w (hs_basis_frame w sign) (hs_swap w p xm)
    (hs_swap w s xm) (hs_swap w q yn) (hs_swap w t yn) (hs_swap w r zl) (hs_swap w u zl)

end

/-! ## RHSpectralRank -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c d i k p t u v w : X}
variable {h : X} {sign : Bool}
variable {A B : X × X} {R T : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X}

/-- Apply the sign once to the coefficients of the common triple. -/
theorem spectral_factor (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A.1) (sign : Bool) :
    ∃ T, hp_axes Q e T ∧ ∀ B : X × X, ∀ b c, hp_coords Q e o f (B.1,b,c) B.2 →
      ∀ t, GramEntry Q e o sign B A t → hp_dot Q e o T (B.1,b,c) t := by
  obtain ⟨u,v,av⟩ := hp_resolve w ra A.2
  obtain ⟨R,ar,hr⟩ := hp_correct_total w sign av.1
  obtain ⟨k,ek⟩ := hs_sign_total w sign e
  obtain ⟨T,kt⟩ := hp_smul_total w (hs_sign_axis w am_unit ek) R
  refine ⟨T,⟨am_closed w kt.1 hr.1,am_closed w kt.2.1 hr.2.1,
    am_closed w kt.2.2 hr.2.2⟩,?_⟩
  rintro B b c bc t ⟨p,ba,pt⟩
  have d := hp_dot_swap w hr (hp_read_dot w bc av (hp_correct_rev w ar) ba)
  refine hp_dot_scale w d kt ?_
  cases sign
  · exact sign_mul w ek pt
  exact am_move w am_one_left ek am_refl pt

/-- Every image lies in the span of the three fixed coordinate columns.
    The same triple works at every row and for all choices of row names. -/
theorem spectral_rank (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (sign : Bool) :
    ∀ u : ι → X, (∀ i, I i → Aligned Q e (u i)) →
    ∃ T, hp_axes Q e T ∧ ∀ i, I i →
      (∃ t, GramRead Q e o sign H Y u (Y i) t) ∧
      (∃ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2) ∧
      ∀ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2 →
        ∀ t, GramRead Q e o sign H Y u (Y i) t → hp_dot Q e o T ((Y i).1,b,c) t := by
  intro u ru
  obtain ⟨A,ra,read⟩ := spectral_lift w sum ry ru sign
  obtain ⟨T,rt,dot⟩ := spectral_factor (A:=A) w ra sign
  exact ⟨T,rt,fun i hi => ⟨spectral_read (B:=Y i) w sum ry ru (ry i hi) sign,
    hp_resolve w (ry i hi) (Y i).2,
    fun b c bc t h => dot (Y i) b c bc t (read (Y i) (ry i hi) t h)⟩⟩

end

/-! ## RHSpectralVolume -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m r t w x y z : X}
variable {sign : Bool}
variable {A B C : X × X}
variable {ι : Type} {I : ι → Prop}
variable {N : ι → ι → X}

/-- The determinant of a diagonal three-column matrix on the axis. -/
theorem spectral_diagonal (w : rw_marked Q e o f M D P)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (ij : am_mul Q e o i j t) (kt : am_mul Q e o k t r) :
    hp_det Q e o (i,o,o) (o,j,o) (o,o,k) r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨ri,am_null w,am_null w⟩,⟨am_null w,rj,am_null w⟩,⟨am_null w,am_null w,rk⟩,
    (o,o,t),⟨⟨o,o,am_zero_left,am_zero_left,(zero o).1⟩,
      ⟨o,o,am_zero_left,am_zero_right w ri,(zero o).1⟩,
      ⟨t,o,ij,am_zero_left,(zero t).1⟩⟩,
    o,o,r,r,am_zero_left,am_zero_left,kt,(zero r).1,(zero r).1⟩

/-- For three orthogonal homogeneous vectors the product of the three
    signed diagonal entries is the norm of their coordinate determinant.
    The internal sign false has two negative coordinate directions. -/
theorem spectral_volume (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A i) (bb : hs_form Q e o sign B B j)
    (cc : hs_form Q e o sign C C k)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o)
    (ax : hp_coords Q e o f (A.1,a,b) A.2)
    (by' : hp_coords Q e o f (B.1,c,d) B.2)
    (cz : hp_coords Q e o f (C.1,x,y) C.2)
    (vol : hp_det Q e o (A.1,a,b) (B.1,c,d) (C.1,x,y) z)
    (zm : am_star Q e o z m) (ij : am_mul Q e o i j t) (kt : am_mul Q e o k t r) :
    am_mul Q e o z m r := by
  have ba := hs_swap w ab am_star_zero
  have ca := hs_swap w ac am_star_zero
  have cb := hs_swap w bc am_star_zero
  exact (hp_gram_det (sign:=sign) (I:=(i,o,o)) (J:=(o,j,o)) (N:=(o,o,k))
    w ax by' cz vol zm ⟨aa,ab,ac⟩ ⟨ba,bb,bc⟩ ⟨ca,cb,cc⟩).mp
    (spectral_diagonal w (hs_axis w aa) (hs_axis w bb) (hs_axis w cc) ij kt)

/-- The product bound also holds when some of the vectors vanish. -/
theorem spectral_product (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A i) (bb : hs_form Q e o sign B B j)
    (cc : hs_form Q e o sign C C k)
    (ab : hs_form Q e o sign A B o) (ac : hs_form Q e o sign A C o)
    (bc : hs_form Q e o sign B C o)
    (ij : am_mul Q e o i j t) (kt : am_mul Q e o k t r) :
    ro_real_square Q e o r := by
  obtain ⟨_,_,ax⟩ := hp_resolve w (hs_args w aa).1 A.2
  obtain ⟨_,_,by'⟩ := hp_resolve w (hs_args w bb).1 B.2
  obtain ⟨_,_,cz⟩ := hp_resolve w (hs_args w cc).1 C.2
  obtain ⟨_,vol⟩ := hp_det_total w ax.1 by'.1 cz.1
  obtain ⟨_,_,zm,_⟩ := am_star_total w (hp_det_axis w vol)
  exact rr_norm w zm (spectral_volume w aa bb cc ab ac bc ax by' cz vol zm ij kt)

end

/-! ## RHSpectralSigns -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k p q r t u v w x y z : X}
variable {h : X}
variable {A B C : X × X}

theorem spectral_compact (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o true A A i) : ro_real_square Q e o i := by
  obtain ⟨_,h,r⟩ := aa
  exact ro_transport w (compact_square w h) r

theorem spectral_strict (w : rw_marked Q e o f M D P)
    (pi : ro_positive Q e o i) (pj : ro_positive Q e o j)
    (ij : am_mul Q e o i j t) : ro_positive Q e o t :=
  ⟨ro_product w pi.1 pj.1 ij,fun z => pj.2 (((am_zero w ij).mp z).resolve_left pi.2)⟩

/-- Orthogonal negative directions of the manuscript form would be
    orthogonal interior vectors in the internal convention. -/
theorem spectral_negative (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o false A A i) (bb : GramEntry Q e o false B B j)
    (ip : IntrinsicSum Q i p o) (jq : IntrinsicSum Q j q o)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q)
    (ab : hs_form Q e o false A B o) : False := by
  obtain ⟨x,xx,xi⟩ := aa
  obtain ⟨y,yy,yj⟩ := bb
  have px := an_unique w ip (an_swap w xi)
  have qy := an_unique w jq (an_swap w yj)
  have posx : ro_positive Q e o x :=
    ⟨ro_transport w pp.1 px,fun h => pp.2 (am_trans px h)⟩
  have posy : ro_positive Q e o y :=
    ⟨ro_transport w pq.1 qy,fun h => pq.2 (am_trans qy h)⟩
  exact ball_lift_live w xx posx (packet_exclusion w yy posy ab xx posx.1).1

/-- Cancelling two signs in a product uses only distributivity. -/
theorem spectral_even (w : rw_marked Q e o f M D P)
    (ip : IntrinsicSum Q i p o) (jq : IntrinsicSum Q j q o)
    (rj : Aligned Q e j) (pp : ro_positive Q e o p) (pq : ro_positive Q e o q)
    (ij : am_mul Q e o i j t) : ro_positive Q e o t := by
  have rp := am_star_axis w (ro_self w pp.1)
  obtain ⟨u,ju,_⟩ := am_total w rj p
  obtain ⟨v,pv,_⟩ := am_total w rp q
  have tu := ag_distrib w ip (aq_comm w ij rj) ju (am_zero_right w rj)
  have uv := ag_distrib w jq (aq_comm w ju rp) pv (am_zero_right w rp)
  have vt := an_unique w uv (an_swap w tu)
  have pos := spectral_strict w pp pq pv
  exact ⟨ro_transport w pos.1 vt,fun h => pos.2 (am_trans vt h)⟩

/-- Three positive directions in the manuscript convention would give a
    negative product of three internal diagonals. The volume identity
    forces that product to be a square. -/
theorem spectral_positive (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o false A A i) (bb : GramEntry Q e o false B B j)
    (cc : GramEntry Q e o false C C k)
    (pi : ro_positive Q e o i) (pj : ro_positive Q e o j) (pk : ro_positive Q e o k)
    (ab : hs_form Q e o false A B o) (ac : hs_form Q e o false A C o)
    (bc : hs_form Q e o false B C o) : False := by
  obtain ⟨x,xx,xi⟩ := aa
  obtain ⟨y,yy,yj⟩ := bb
  obtain ⟨z,zz,zk⟩ := cc
  obtain ⟨t,xy,_⟩ := am_total w (hs_axis w xx) y
  obtain ⟨_,zt,_⟩ := am_total w (hs_axis w zz) t
  have pos := spectral_even w xi yj (hs_axis w yy) pi pj xy
  have norm := spectral_product w xx yy zz ab ac bc xy zt
  have nonneg := ro_quot w pos.1 norm pos.2 zt
  exact pk.2 (ro_proper w nonneg pk.1 zk).2

end

/-! ## RHSpectralDirections -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d i m p t w x z : X}
variable {sign : Bool}
variable {A B C : X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {u₁ u₂ : ι → X}

/-- The compact quadratic form is nonnegative on the whole
    coefficient space, including vectors in its kernel. -/
theorem spectral_psd (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (p : GramMixed Q e o true H Y u₁ u₁ x) :
    ro_real_square Q e o x := by
  obtain ⟨_,ra,lift⟩ := spectral_lift w sum ry ru true
  exact spectral_compact w (spectral_mixed w sum ry ra lift ru lift p)

theorem spectral_nonnegative (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o true I H Y c u₁) :
    ro_real_square Q e o c := by
  obtain ⟨_,_,_,_,pos,m,mix⟩ := spectral_eigen w sum ry eig
  exact ro_quot w pos.1 (spectral_psd w sum ry eig.1 mix) pos.2 m

theorem spectral_opposed (w : rw_marked Q e o f M D P)
    (cp : IntrinsicSum Q c p o) (pp : ro_positive Q e o p)
    (pd : ro_positive Q e o d) (cd : am_mul Q e o c d t) :
    ∃ z, ro_positive Q e o z ∧ IntrinsicSum Q t z o := by
  have rd := am_star_axis w (ro_self w pd.1)
  obtain ⟨z,dz,_⟩ := am_total w rd p
  exact ⟨z,spectral_strict w pd pp dz,ag_distrib w cp (aq_comm w cd rd) dz (am_zero_right w rd)⟩

theorem spectral_vanish (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (eig : GramEigen Q e o sign I H Y c u₁) (orth : IndexPair Q e o H u₁ u₂ o) :
    GramMixed Q e o sign H Y u₁ u₂ o :=
  by
    obtain ⟨_,_,_,_,rc⟩ := spectral_norm w sum eig
    exact spectral_eigen_scale w sum eig orth (am_zero_right w rc)

/-- The order reversal of the lifted form leaves orthogonality intact. -/
theorem spectral_miss (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ra : Aligned Q e A.1) (read : ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign H Y u₁ B t → GramEntry Q e o sign B A t)
    (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (other : ∀ C : X × X, Aligned Q e C.1 →
      ∀ t, GramRead Q e o sign H Y u₂ C t → GramEntry Q e o sign C B t)
    (miss : GramMixed Q e o sign H Y u₁ u₂ o) : hs_form Q e o sign A B o :=
  hs_swap w (spectral_zero w (spectral_mixed w sum ry ra read rv other miss) am_refl)
    am_star_zero

end

/-! ## RHSpectralIndex -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j p t w : X}
variable {sign : Bool}
variable {A B C : X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X}
variable {κ : Type} {J : κ → Prop}
variable {F : κ → ι → X} {α β γ δ : κ}

/-- Bounds for arbitrary mutually orthogonal directions of the pullback form.
    The labels need not have distinct eigenvalues or even be eigenvectors. -/
theorem spectral_one (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ j, J j → ∀ i, I i → Aligned Q e (F j i))
    (orth : ∀ i j, J i → J j → i ≠ j → GramMixed Q e o false H Y (F i) (F j) o)
    (val : ∀ i, J i → ∃ t, GramMixed Q e o false H Y (F i) (F i) t ∧
      ∃ p, ro_positive Q e o p ∧ IntrinsicSum Q t p o)
    {α β : κ} (ha : J α) (hb : J β)
    (nab : α ≠ β) : False := by
  obtain ⟨A,ra,la⟩ := spectral_lift w sum ry (ru _ ha) false
  obtain ⟨_,ma,pa,sa,za⟩ := val _ ha
  have aa := spectral_mixed w sum ry ra la (ru _ ha) la ma
  obtain ⟨B,rb,lb⟩ := spectral_lift w sum ry (ru _ hb) false
  obtain ⟨_,mb,pb,sb,zb⟩ := val _ hb
  have bb := spectral_mixed w sum ry rb lb (ru _ hb) lb mb
  have ab := spectral_miss w sum ry ra la (ru _ hb) lb (orth _ _ ha hb nab)
  exact spectral_negative w aa bb za zb sa sb ab

theorem spectral_two (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ j, J j → ∀ i, I i → Aligned Q e (F j i))
    (orth : ∀ i j, J i → J j → i ≠ j → GramMixed Q e o false H Y (F i) (F j) o)
    (val : ∀ i, J i → ∃ t, GramMixed Q e o false H Y (F i) (F i) t ∧
      ro_positive Q e o t)
    {α β γ : κ} (ha : J α) (hb : J β) (hc : J γ)
    (nab : α ≠ β) (nac : α ≠ γ) (nbc : β ≠ γ) : False := by
  obtain ⟨A,ra,la⟩ := spectral_lift w sum ry (ru _ ha) false
  obtain ⟨_,ma,pa⟩ := val _ ha
  have aa := spectral_mixed w sum ry ra la (ru _ ha) la ma
  obtain ⟨B,rb,lb⟩ := spectral_lift w sum ry (ru _ hb) false
  obtain ⟨_,mb,pb⟩ := val _ hb
  have bb := spectral_mixed w sum ry rb lb (ru _ hb) lb mb
  obtain ⟨C,rc,lc⟩ := spectral_lift w sum ry (ru _ hc) false
  obtain ⟨_,mc,pc⟩ := val _ hc
  have cc := spectral_mixed w sum ry rc lc (ru _ hc) lc mc
  have ab := spectral_miss w sum ry ra la (ru _ hb) lb (orth _ _ ha hb nab)
  have ac := spectral_miss w sum ry ra la (ru _ hc) lc (orth _ _ ha hc nac)
  have bc := spectral_miss w sum ry rb lb (ru _ hc) lc (orth _ _ hb hc nbc)
  exact spectral_positive w aa bb cc pa pb pc ab ac bc

theorem spectral_three (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ j, J j → ∀ i, I i → Aligned Q e (F j i))
    (orth : ∀ i j, J i → J j → i ≠ j → GramMixed Q e o sign H Y (F i) (F j) o)
    (val : ∀ i, J i → ∃ t, GramMixed Q e o sign H Y (F i) (F i) t ∧
      ¬ SameRow Q t o)
    {α β γ δ : κ} (ha : J α) (hb : J β) (hc : J γ) (hd : J δ)
    (nab : α ≠ β) (nac : α ≠ γ) (nad : α ≠ δ) (nbc : β ≠ γ) (nbd : β ≠ δ) (ncd : γ ≠ δ) : False := by
  obtain ⟨A,ra,la⟩ := spectral_lift w sum ry (ru _ ha) sign
  obtain ⟨_,ma,pa⟩ := val _ ha
  have aa := spectral_mixed w sum ry ra la (ru _ ha) la ma
  obtain ⟨B,rb,lb⟩ := spectral_lift w sum ry (ru _ hb) sign
  obtain ⟨_,mb,pb⟩ := val _ hb
  have bb := spectral_mixed w sum ry rb lb (ru _ hb) lb mb
  obtain ⟨C,rc,lc⟩ := spectral_lift w sum ry (ru _ hc) sign
  obtain ⟨_,mc,pc⟩ := val _ hc
  have cc := spectral_mixed w sum ry rc lc (ru _ hc) lc mc
  obtain ⟨D,rd,ld⟩ := spectral_lift w sum ry (ru _ hd) sign
  obtain ⟨_,md,pd⟩ := val _ hd
  have dd := spectral_mixed w sum ry rd ld (ru _ hd) ld md
  have ab := spectral_miss w sum ry ra la (ru _ hb) lb (orth _ _ ha hb nab)
  have ac := spectral_miss w sum ry ra la (ru _ hc) lc (orth _ _ ha hc nac)
  have ad := spectral_miss w sum ry ra la (ru _ hd) ld (orth _ _ ha hd nad)
  have bc := spectral_miss w sum ry rb lb (ru _ hc) lc (orth _ _ hb hc nbc)
  have bd := spectral_miss w sum ry rb lb (ru _ hd) ld (orth _ _ hb hd nbd)
  have cd := spectral_miss w sum ry rc lc (ru _ hd) ld (orth _ _ hc hd ncd)
  exact pd (spectral_four w aa bb cc dd pa pb pc ab ac bc ad bd cd)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
