import RHContactRigid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- A total change preserves forward agreement and leaves one
    reading unchanged. No preimages or backward implications. -/
def ContactForward (Q : X → X → Prop) (f : X) (M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧
  (∀ {k x y u v}, ¬ Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v) ∧
  ∀ {x y}, M x y → Same Q f x y

theorem contact_saturate (m : ContactForward Q f M) :
    ContactForward Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨u,h⟩ := m.1 x
    exact ⟨u,u,h,am_refl⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨b,yb,bv⟩ h t kt
    exact (au t).symm.trans ((m.2.1 nk xa yb h t kt).trans (bv t))
  rintro x y ⟨z,xz,zy⟩ t ft
  exact (m.2.2 xz t ft).trans (zy t)

/-- Read a forward change in the coordinates of a paired motion.
    Surjectivity of the new change is conditional here. -/
theorem contact_conjugate (sym : ∀ x y, Q x y → Q y x)
    (m : ContactForward Q f M) (p : sc_pair Q H G) :
    let N := fun x y => ∃ a b, H a x ∧ M a b ∧ H b y
    ContactForward Q f N ∧ ((∀ y, ∃ x, M x y) → ∀ y, ∃ x, N x y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ h
    exact hs_pair_same sym (rb_shift_back p) bu dv
      (m.2.1 nk ab cd (hs_pair_same sym p ax cy h))
  · rintro x y ⟨a,b,ax,ab,by'⟩
    exact hs_pair_same sym (rb_shift_back p) ax by' (m.2.2 ab)
  intro onto y
  obtain ⟨b,by'⟩ := p.1.2.1 y
  obtain ⟨a,ab⟩ := onto b
  obtain ⟨x,ax⟩ := p.1.1 a
  exact ⟨x,a,b,ax,ab,by'⟩

/-- The incoming point n is geometric. Evaluating it gives a blank
    for every such forward change, before the proof of surjectivity. -/
theorem contact_predecessor (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (nf : R n f) (m : ContactForward Q f M) (oe : M o e) (nz : M n z) :
    Origin Q z := by
  obtain ⟨y,fy⟩ := m.1 f
  obtain ⟨x,xy⟩ := rot.1.right y
  have ff := (rot.1.edge fe fe).mpr loop
  have ne : ¬ Origin Q e := fun h => h e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ye := (m.2.1 ne fy oe fo e (.inl rfl)).mpr loop
  have yf := (m.2.2 fy f (.inl rfl)).mp ff
  have xf := (rot.1.edge xy fe).mpr ye
  have xn := (rot.1.edge xy nf).mpr yf
  have nx : ¬ Origin Q x := fun h => h f xf
  have zy := m.2.1 nx nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
  have silent : sx_quiet Q x z := fun t xt zt =>
    rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have ez := (cover z).resolve_left
    (fun ⟨t,ft,zt⟩ => hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt))
  obtain ⟨_,_,p,ep⟩ := (contact_reach sym loop run en).resolve_left (fun h => h x (sym _ _ xn))
  rcases contact_reach sym loop run ez with blank|⟨_,_,q,eq⟩
  · exact blank
  have pair := sc_join (rb_shift_back p) q
  obtain ⟨v,xv⟩ := pair.2.1.1 x
  have zv := (pair.2.2 ⟨e,ep,eq⟩ xv).mp (sym _ _ xn)
  obtain ⟨t,xt,zt⟩ := rw_hit sym (rw_line.mpr ((pair.2.1.2.2 xv x).mp am_unit)) zv
  exact (silent t xt zt).elim

#print axioms ContactForward
#print axioms contact_saturate
#print axioms contact_conjugate
#print axioms contact_predecessor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
