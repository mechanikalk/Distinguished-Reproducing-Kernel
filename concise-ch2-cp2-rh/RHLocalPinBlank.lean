import RHLocalPinAxis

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

/-- The forward image of the predecessor misses both directions.
    The second silence follows by testing against the incoming corner. -/
theorem pin_predecessor_miss (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (en : Aligned Q e n) (nz : M n z) : sx_quiet Q e z ∧ sx_quiet Q f z := by
  have run := ((raw_whole sym loop).mp whole).1
  have fz : sx_quiet Q f z := fun t ft zt =>
    hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt)
  refine ⟨?_,fz⟩
  rcases pin_split sym loop whole pin fz with ez|silent
  · obtain ⟨x,xy⟩ := rot.1.right y
    have ff := (rot.1.edge fe fe).mpr loop
    have yf := (m.2.2 fy f (.inl rfl)).mp ff
    have xf := (rot.1.edge xy fe).mpr ye
    have xn := (rot.1.edge xy nf).mpr yf
    have nx : ¬ Origin Q x := fun h => h f xf
    have zy := m.2.1 nx nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
    have silent : sx_quiet Q x z := fun t xt zt =>
      rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
    obtain ⟨_,_,p,ep⟩ := (contact_reach sym loop run en).resolve_left (fun h => h x (sym _ _ xn))
    rcases contact_reach sym loop run ez with blank|⟨_,_,q,eq⟩
    · exact fun t _ => blank t
    have pair := sc_join (rb_shift_back p) q
    obtain ⟨v,xv⟩ := pair.2.1.1 x
    have zv := (pair.2.2 ⟨e,ep,eq⟩ xv).mp (sym _ _ xn)
    obtain ⟨t,xt,zt⟩ := rw_hit sym (rw_line.mpr ((pair.2.1.2.2 xv x).mp am_unit)) zv
    exact (silent t xt zt).elim
  exact silent

/-- Silence at the unit is impossible for a live point aligned with
    a live scalar. -/
theorem pin_clear (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (en : Aligned Q e n) (nn : Q n n)
    (nx : Aligned Q n x) (ex : sx_quiet Q e x) : Origin Q x := by
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  have along := total_aligned_flip ((p.1.2.2 h x).mpr (total_aligned_flip nx))
  rcases contact_reach sym loop run along with z|⟨_,_,q,k⟩
  · exact z
  obtain ⟨v,ev⟩ := q.2.1.1 e
  obtain ⟨t,et,xt⟩ := rw_hit sym (rw_line.mpr ((q.2.1.2.2 ev e).mp am_unit))
    ((q.2.2 k ev).mp loop)
  exact (ex t et xt).elim

/-- If the predecessor and e differ, the silent output cannot share
    a test with the predecessor. If they agree, use a moving paired
    test on the output and compare its two resulting rows. -/
theorem pin_predecessor_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (move : ∃ a H G, ¬ SameRow Q e a ∧ sc_pair Q H G ∧ H e a ∧ H a e)
    (en : Aligned Q e n) (nz : M n z) : Origin Q z := by
  have run := ((raw_whole sym loop).mp whole).1
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨ez,fz⟩ := pin_predecessor_miss sym loop whole rot fe nf m fy ye pin en nz
  have compare {b t : X} (eb : sx_quiet Q e b) (fb : sx_quiet Q f b)
      (nt : Q n t) (bt : Q b t) : Q z t ↔ Q e t := by
    obtain ⟨u,bu⟩ := m.1 b
    have ue := pin_landing loop rot fe m fy ye pin eb fb bu
    have live : ¬ Origin Q t := fun h => h n (sym _ _ nt)
    exact (m.2.1 live nz bu (rb_shift_meet sym nt bt) t (.inl rfl)).trans (ue t)
  rcases rw_line.mpr en with same|apart
  · obtain ⟨a,H,G,diff,p,ea,_⟩ := move
    obtain ⟨b,zb⟩ := p.1.1 z
    have eb := oc_quiet sym p zb ez
    have fb := oc_quiet sym p zb fz
    apply (sc_origin p zb).mpr
    refine pin_clear sym loop run en nn ?_ eb
    apply rw_align
    right
    rintro ⟨t,nt,bt⟩
    have et := (same t).mpr nt
    have zt := (compare eb fb nt bt).mpr et
    have fixed := ge_touch (p.1.aligned zb) zt bt
    exact diff (ge_pass sym p zb fixed ea ⟨t,zt,et⟩)
  refine pin_clear sym loop run en nn ?_ ez
  apply rw_align
  right
  rintro ⟨t,nt,zt⟩
  exact apart ⟨t,(compare ez fz nt zt).mp zt,nt⟩

#print axioms pin_predecessor_miss
#print axioms pin_clear
#print axioms pin_predecessor_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
