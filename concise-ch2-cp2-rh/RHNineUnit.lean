import RHNineSigns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


variable {s : Bool} {k x y u v t : Pt} {H G : Pt → Pt → Prop}

theorem nine_radial (s : Bool) (k : Pt) : Radial (Links (table s)) k (scale .m k) := by
  right
  rintro ⟨w,kw,nw⟩
  have h := nine_link.mp nw
  rw [dot_comm,dot_scale,dot_comm w] at h
  exact opposite s _ (nine_link.mp kw) h

theorem sign_square (b : Bool) (x : Pt) :
    scale (signed b .p) (scale (signed b .p) x) = x := by
  rcases x with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> rfl

theorem along_flip (h : Aligned (Links (table s)) k x) :
    Aligned (Links (table s)) k (scale .m x) := by
  rcases Decidable.em (k=O) with rfl|nk
  · exact rw_align (.inr (fun ⟨t,ot,_⟩ => nine_origin s t ot))
  rcases nine_along nk (frame_direction.mpr h) with rfl|rfl|rfl
  · exact h
  · exact rw_align (nine_radial _ _)
  rw [show scale .m (scale .m k) = k from sign_square true k]
  exact rw_align (.inl rfl)

theorem sign_isometry (b : Bool) (x y : Pt) :
    dot (scale (signed b .p) x) (scale (signed b .p) y) = dot x y := by
  rw [dot_twice]
  cases b <;> cases dot x y <;> rfl

theorem sign_motion (s : Bool) (b : Bool) :
    pmv_pair (Links (table s)) (fun x u => u=scale (signed b .p) x)
      (fun y v => v=scale (signed b .p) y) := by
  have line : LineMotion (Links (table s)) (fun x u => u=scale (signed b .p) x) := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨_,(sign_square b y).symm⟩,?_⟩
    rintro x _ rfl k
    cases b
    · exact Iff.rfl
    refine ⟨along_flip,fun h => ?_⟩
    have a := along_flip h
    rw [show scale .m (scale (signed true .p) x) = x from sign_square true x] at a
    exact a
  refine ⟨line,line,?_⟩
  rintro x y _ _ rfl rfl h
  exact nine_link.mpr ((sign_isometry _ _ _).trans (nine_link.mp h))

theorem sign_chain {b : Bool} (h : ∀ x u, H x u → u=scale (signed b .p) x)
    (total : ∀ x, ∃ u, H x u) :
    Chain H (Links (table s)) x y ↔ times (signed b .p) (dot x y) = target s := by
  have eq : dot (scale (signed b .p) x) y = times (signed b .p) (dot x y) := by
    rw [dot_comm,dot_scale,dot_comm y]
  constructor
  · rintro ⟨a,ha,ay⟩
    rw [h _ _ ha] at ay
    exact eq.symm.trans (nine_link.mp ay)
  intro hit
  obtain ⟨a,ha⟩ := total x
  exact ⟨_,(h _ _ ha) ▸ ha,nine_link.mpr (eq.trans hit)⟩

/-- The earlier, motion-based comparison sees the same pairing.
    Identity and negation separate all three values. -/
theorem nine_same : ent_same (Links (table s)) x y u v ↔ dot x y = dot u v := by
  constructor
  · intro test
    have same (b : Bool) : times (signed b .p) (dot x y) = target s ↔
        times (signed b .p) (dot u v) = target s := by
      have pair := sign_motion s b
      have c := fun a d => @sign_chain s a d _ b (fun _ _ h => h) pair.1.1
      exact (c x y).symm.trans ((test _ _ pair).trans (c u v))
    exact signed_test s _ _ (same false) (same true)
  intro eq A B pair
  obtain ⟨b,h⟩ := uniform_sign pair
  apply (sign_chain h pair.1.1).trans
  rw [eq]
  exact (sign_chain h pair.1.1).symm

theorem nine_kernel : ent_kernel (Links (table s)) I x y t ↔ t=axis (dot x y) := by
  constructor
  · rintro ⟨rt,h⟩
    have eq := (nine_same.mp h).trans (dot_i t)
    have z : t.2=F.z := by
      rcases nine_along (by decide : I ≠ O) (frame_direction.mpr (rw_align rt)) with rfl|e|e
      · rfl
      · rw [← e]; rfl
      rw [e]; rfl
    exact Prod.ext eq.symm z
  rintro rfl
  refine ⟨?_,nine_same.mpr (dot_i (axis (dot x y))).symm⟩
  cases dot x y
  · exact .inr (fun ⟨a,_,oa⟩ => nine_origin s a oa)
  · exact .inl rfl
  exact nine_radial s I

theorem nine_paired (p : pmv_pair (Links (table s)) H G) (hx : H x u) (gy : G y v) :
    dot u v = dot x y := by
  obtain ⟨b,h,g⟩ := nine_signs p
  rw [h _ _ hx,g _ _ gy]
  exact sign_isometry b x y

theorem nine_frame_unit (s : Bool) (e : Pt) : FrameUnit (Links (table s)) e := by
  intro D p x y u v hx hy t
  have q := nine_paired p hx hy
  exact ⟨fun r => ⟨r.1,nine_same.mpr (q.trans (nine_same.mp r.2))⟩,
    fun r => ⟨r.1,nine_same.mpr (q.symm.trans (nine_same.mp r.2))⟩⟩

/-- At the negative unit the older axial witness would have to
    square a single line motion. Every such square is the identity. -/
theorem nine_no_axis (s : Bool) : ¬ sgl_axis (Links (table s)) I O := by
  intro a
  rcases a _ (nine_radial s I) with z|⟨H,G,x,y,p,hit,xy,pin⟩
  · exact (show scale .m I ≠ O from by decide) z
  obtain ⟨u,iu,um⟩ := (sgl_witness p hit xy pin).1
  obtain ⟨b,h⟩ := uniform_sign p
  have bad := h _ _ um
  rw [h _ _ iu,sign_square] at bad
  exact (show scale .m I ≠ I from by decide) bad

theorem nine_no_access (s : Bool) (e : Pt) : ¬ FrameAccess (Links (table s)) e :=
  fun acc => nine_no_datum s (frame_unit_datum.mp ⟨e,acc,nine_frame_unit s e⟩)

#print axioms nine_radial
#print axioms sign_square
#print axioms along_flip
#print axioms sign_isometry
#print axioms sign_motion
#print axioms sign_chain
#print axioms nine_same
#print axioms nine_kernel
#print axioms nine_paired
#print axioms nine_frame_unit
#print axioms nine_no_axis
#print axioms nine_no_access
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
