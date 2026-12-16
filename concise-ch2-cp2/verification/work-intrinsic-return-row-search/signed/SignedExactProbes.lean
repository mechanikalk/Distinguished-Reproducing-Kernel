import SignedExactScan
import SignedExactSingle
import SignedFocusReturn
import SignedRayEvery
import SignedColMotion
import SignedShiftSite
import InterNormalize
import InterSwap
import SignedColAxes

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

/-- The literal formula contains no chart. Identify its two independent
    movement tests with the tests on incidences and triples. -/
theorem hs_exact_scan_parts :
    hs_exact_scan Q e o ↔
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∀ x, Aligned Q e x →
        (∃ t, Aligned Q e t ∧ ∀ y, Aligned Q e y → (Q y t ↔ y=x)) ∨
        (∃ t, ∀ y, Aligned Q e y → (Aligned Q t y ↔ y=x))) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      hs_rectangle Q e ∧ ∃ G, hs_col_action Q G ∧ G o e := by
  constructor
  · rintro ⟨sym,zero,read,turn,joint,G,oe,left,right,triples⟩
    refine ⟨sym,zero,read,?_,joint,G,⟨left,right,?_⟩,oe⟩
    · intro x xe
      obtain ⟨a,V,xa,ea,l,r,edge⟩ := turn x xe
      exact ⟨a,V,⟨l,r,edge⟩,xa,ea⟩
    intro x y z a b c xa yb zc
    exact hs_col_read.trans ((triples xa yb zc).trans hs_col_read.symm)
  rintro ⟨sym,zero,read,turn,joint,G,g,oe⟩
  refine ⟨sym,zero,read,?_,joint,G,oe,g.1,g.2.1,?_⟩
  · intro x xe
    obtain ⟨a,V,d,xa,ea⟩ := turn x xe
    exact ⟨a,V,xa,ea,d.left,d.right,d.edge⟩
  intro x y z a b c xa yb zc
  exact hs_col_read.symm.trans ((g.2.2 xa yb zc).trans hs_col_read)

/-- Either probe separates actual names, even when the second name
    was only known to have the same contact row. -/
theorem hs_exact_scan_names (s : hs_exact_scan Q e o) : DistinctAxis Q e := by
  intro x y rx row
  have ex := rw_align rx
  have ey : Aligned Q e y := ⟨x,rx,am_rev row⟩
  rcases (hs_exact_scan_parts.mp s).2.2.1 x ex with ⟨t,_,p⟩|⟨t,p⟩
  · exact (p y ey).mp ((row t).mpr ((p x ex).mpr rfl))
  obtain ⟨a,ta,ax⟩ := (p x ex).mpr rfl
  exact (p y ey).mp ⟨a,ta,am_trans ax (am_rev row)⟩

/-- The probe for the reference itself either produces an axial
    contact or identifies the reference with the blank. In the
    second case the direction probe forces the entire carrier to
    collapse. In the first, the blank probe supplies a transverse
    witness. Every middle reached in two placements with a shared
    column gives a normalized frame, keeping the original blank. -/
theorem hs_exact_scan_split (s : hs_exact_scan Q e o) :
    let step (v x y : X) := ∃ H J, pmv_pair Q H J ∧ H x y ∧ J v e
    let middle (i : X) := ∃ v k, Q k e ∧ step v e i ∧ step v i k
    (¬ Origin Q e ∧ (∃ i, middle i) ∧ ∀ i, middle i →
      Aligned Q e i ∧ DistinctAxis Q i ∧ ∃ j N D U, dc_marked Q i o j N D U) ∨
    (∀ x, x=o) := by
  obtain ⟨sym,zero,read,turn,joint,G,g,oe⟩ := hs_exact_scan_parts.mp s
  have eo := total_aligned_flip (hs_col_blank zero e)
  rcases read e am_unit with ⟨a,ea,probe⟩|⟨t,probe⟩
  · have hit := (probe e am_unit).mpr rfl
    rcases read o eo with ⟨b,_,p⟩|⟨z,p⟩
    · exact (zero b ((p o eo).mpr rfl)).elim
    have off : ¬ Aligned Q e z := by
      intro ez
      have eq := (p e am_unit).mp (total_aligned_flip ez)
      exact zero a (eq ▸ hit)
    have test := hs_rectangle_single joint
    have focus : hs_focus Q e o :=
      ⟨sym,zero,fun al => hs_orbit_axes zero test al,turn,G,e,z,g,oe,off⟩
    obtain ⟨u,v,first,second⟩ := (test a ea).resolve_left (fun h => h e (sym e a hit))
    refine .inl ⟨fun h => h a hit,⟨u,v,a,sym e a hit,first,second⟩,?_⟩
    obtain ⟨f,R,plane⟩ := hs_focus_plane focus ⟨e,a,ea,hit⟩
    have outside := hs_focus_off focus
    have comm : hs_pair_order Q := fun h m xa ab xc cd =>
      hs_rectangle_order sym zero outside (hs_focus_live focus) joint h m xa ab xc cd
    obtain ⟨_,_,raw⟩ := hs_alt_grid plane (hs_focus_hom focus) test comm
    obtain ⟨l,D,w⟩ := il_turn raw
    rintro i ⟨t,k,ke,start,finish⟩
    obtain ⟨H,J,pair,ei,ik,_⟩ := hs_rectangle_leg sym zero outside test start finish start
    have radial : ∀ {x}, Radial Q i x → Aligned Q e x := fun {_} ix =>
      total_aligned_flip ((pair.1.2.2 ei _).mpr (total_aligned_flip (rw_align ix)))
    have pin : DistinctAxis Q e := fun {_ _} rx yx => hs_exact_scan_names s rx yx
    refine ⟨pair.1.aligned ei,fun {_ _} ix row => pin (rw_exact pin (radial ix)) row,?_⟩
    have d := w.2.2.2.2.1
    obtain ⟨j,ji⟩ := d.right i
    have move := ir_pair d.flip pair
    have lj : ir_push (fun x y => D y x) H l j := ⟨e,i,w.2.2.2.2.2.1,ji,ei⟩
    obtain ⟨N,m,oi,shift⟩ := dc_move_shift w pair ei move.1 lj
    obtain ⟨U,grid⟩ := dc_grid_at w pair ei ik ke
    refine ⟨j,N,D,U,sym,m,oi,?_,d,ji,shift,grid⟩
    intro x ix jx
    exact oc_quiet sym move lj w.2.2.2.1 x (rw_exact pin (radial ix)) jx
  have eq := (probe o eo).mp (total_aligned_flip (hs_col_blank zero t))
  subst e
  have eqt := (probe t (hs_col_blank zero t)).mp am_unit
  subst t
  exact .inr (fun x => (probe x (hs_col_blank zero x)).mp (hs_col_blank zero x))

/-- The named datum and a marked, separated direction follow before
    either kernel is constructed. Retain the direction of the probe. -/
theorem hs_exact_scan_normal (s : hs_exact_scan Q e o) (live : ¬ ∀ x, x=o) :
    Concise.ContactInput.datum Q ∧
      ∃ i, Aligned Q e i ∧ rw_at Q i ∧ DistinctAxis Q i := by
  obtain ⟨_,⟨i,mid⟩,frame⟩ := (hs_exact_scan_split s).resolve_right live
  obtain ⟨ei,pin,j,N,D,U,w⟩ := frame i mid
  have row := ixc_restore w
  have input := ls_input.mp ⟨i,o,N,j,_,rw_restore row pin⟩
  exact ⟨input,i,ei,⟨o,j,N,_,U,row⟩,pin⟩

/-- A contact probe reads every nonblank point of the reference
    line. A single transverse direction reads the blank. -/
theorem hs_exact_scan_build (rows : Concise.ContactInput.rows Q)
    (ne : ¬ Origin Q e) (pin : DistinctAxis Q e) (zero : Origin Q o) :
    hs_exact_scan Q e o := by
  obtain ⟨i,z,d,M,D,P,w⟩ := rw_literal.mp rows
  have zo := pin (rw_exact pin (total_aligned_flip (hs_col_blank zero e)))
    (hs_shift_blank (ra_origin w) zero)
  subst z
  obtain ⟨f,R,N,base,closed⟩ := hs_frame_supply w
  have test := (hs_orbit_frame base).mpr closed
  obtain ⟨ni,outside⟩ := hs_orbit_outside base
  obtain ⟨sym,_,level,rot,fi,slide,oi,cover,turn⟩ := base
  have ray : hs_ray_frame Q i o f R N := ⟨sym,zero,rot,fi,slide,oi,cover,turn,test⟩
  have off : ¬ Aligned Q i f := by
    apply (hs_ray_transverse ray).mp
    intro none
    rcases level with ii|⟨n,no,ni'⟩
    · exact none i i am_unit ii
    have col := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
    exact none n i (total_aligned_flip col) ni'
  have plane : hs_local_plane Q i o f R :=
    hs_local_site ⟨sym,zero,rot,fi,off,cover,turn,test⟩
  obtain ⟨G,g,oe⟩ := hs_shift_all plane w.2.1 w.2.2.1 e
  obtain ⟨b,_,_,_,away⟩ := hs_col_perp plane ne
  have other : hs_interchange Q e := by
    apply hs_orbit_of_roots
    intro x ex
    rcases ag_classify w x with blank|⟨k,xk⟩
    · exact .inl blank
    obtain ⟨A,B,p,ex'⟩ := af_orbit w ne (fun h => h k xk) ex
    obtain ⟨H,J,q,two,_⟩ := hs_orbit_factor sym zero outside ni test (pmv_of p)
    obtain ⟨u,eu,ux⟩ := two ex'
    exact .inr ⟨H,J,u,q,eu,ux⟩
  have comm : hs_pair_order Q := by
    intro H J A B x a y c l h m xa ay xc cl
    exact hs_pencil_commute sym rot fi zero slide oi plane.2.2.2.2.2.2.2
      outside h m xa ay xc cl
  have joint := hs_rectangle_of sym zero (fun all => away (all b)) other comm
  refine hs_exact_scan_parts.mpr ⟨sym,zero,?_,fun x _ => hs_ray_turn w ne x,
    joint,G,hs_col_flat plane g,oe⟩
  intro x ex
  have rx := rw_exact pin ex
  rcases hs_col_status plane x with empty|live
  · refine .inr ⟨b,?_⟩
    intro y ey
    refine ⟨fun by' => ?_,?_⟩
    · rcases hs_col_status plane y with yz|ny
      · exact pin rx (hs_shift_blank yz empty)
      exact (away (hs_col_join plane ny ey (total_aligned_flip by'))).elim
    rintro rfl
    exact total_aligned_flip (hs_col_blank empty b)
  obtain ⟨t,xt,hit⟩ := hs_col_axis plane live
  refine .inl ⟨t,hs_col_join plane live ex xt,?_⟩
  intro y ey
  exact ⟨fun yt => pin rx (ge_touch (hs_col_join plane ne (total_aligned_flip ey) ex) yt hit),
    fun yx => yx.symm ▸ hit⟩

/-- No extra hypothesis identifies a blank probe. The only case
    lacking a contact is a single point with empty incidence. -/
theorem hs_exact_scan_class :
    hs_exact_scan Q e o ↔ Origin Q o ∧
      ((Concise.ContactInput.rows Q ∧ ¬ Origin Q e ∧ DistinctAxis Q e) ∨ (∀ x, x=o)) := by
  constructor
  · intro s
    refine ⟨(hs_exact_scan_parts.mp s).2.1,?_⟩
    rcases hs_exact_scan_split s with ⟨live,⟨i,mid⟩,frame⟩|all
    · obtain ⟨_,_,j,N,D,U,w⟩ := frame i mid
      exact .inl ⟨rw_literal.mpr ⟨i,o,j,N,_,U,ixc_restore w⟩,live,hs_exact_scan_names s⟩
    exact .inr all
  rintro ⟨zero,⟨rows,ne,pin⟩|all⟩
  · exact hs_exact_scan_build rows ne pin zero
  have none (x : X) : Origin Q x := (all x).symm ▸ zero
  refine hs_exact_scan_parts.mpr ⟨fun x y h => (none x y h).elim,zero,?_,
    fun x h => (none x e h).elim,fun a _ _ _ => .inl (none a),Eq,?_,(all e).symm⟩
  · intro x _
    exact .inr ⟨o,fun y _ => ⟨fun _ => (all y).trans (all x).symm,fun _ => hs_col_blank zero y⟩⟩
  exact ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro _ _ _ _ _ _ rfl rfl rfl; exact Iff.rfl⟩

/-- On this test a distinction anywhere in the state is enough.
    The probe at the blank supplies an actual transverse direction. -/
theorem hs_exact_scan_datum :
    Concise.ContactInput.datum Q ↔
      (∃ e o, hs_exact_scan Q e o) ∧ ∃ x y : X, x ≠ y := by
  constructor
  · intro h
    obtain ⟨k,a,M,j,D,frame⟩ := ls_input.mpr h
    obtain ⟨pin,P,w⟩ := rw_fixed.mp frame
    have nk := pmx_live w.1 (ra_step w)
    exact ⟨⟨k,a,hs_exact_scan_build (rw_literal.mpr ⟨k,a,j,M,D,P,w⟩) nk pin (ra_origin w)⟩,
      k,a,fun ka => nk (ka.symm ▸ ra_origin w)⟩
  rintro ⟨⟨k,a,s⟩,x,y,xy⟩
  exact (hs_exact_scan_normal s (fun all => xy ((all x).trans (all y).symm))).1

/-- The exact identity law for the candidate unit needs only its
    action on scalar names. The direction can be chosen independently
    of any normalized solution of the row conditions. -/
theorem hs_exact_rows_identity :
    Concise.ContactInput.datum Q ↔ Concise.ContactInput.rows Q ∧
      ∃ k a, Origin Q a ∧ ∀ x y, Aligned Q k x → am_mul Q k a k x y → y=x := by
  constructor
  · intro h
    obtain ⟨i,a,M,j,D,frame⟩ := ls_input.mpr h
    obtain ⟨pin,P,w⟩ := rw_fixed.mp frame
    exact ⟨rw_literal.mpr ⟨i,a,j,M,D,P,w⟩,i,a,ra_origin w,fun _ _ ix act =>
      pin (rw_exact pin ix) (am_congr w act am_one_left am_refl am_refl)⟩
  rintro ⟨rows,k,a,zero,keep⟩
  have pin : DistinctAxis Q k := fun {_ _} r row =>
    keep _ _ (rw_align r) (hs_exact_name (am_rev row))
  have live : ¬ Origin Q k := by
    intro blank
    obtain ⟨j,_,_,_,_,_,w⟩ := rw_literal.mp rows
    have eq := keep j a (hs_col_blank blank j) (.inl ⟨hs_shift_blank blank zero,am_refl⟩)
    exact pmx_live w.1 (ra_step w) (eq ▸ zero)
  exact (hs_exact_scan_normal (hs_exact_scan_build rows live pin zero)
    (fun all => live ((all k).symm ▸ zero))).1

#print axioms hs_exact_scan_parts
#print axioms hs_exact_scan_names
#print axioms hs_exact_scan_split
#print axioms hs_exact_scan_normal
#print axioms hs_exact_scan_build
#print axioms hs_exact_scan_class
#print axioms hs_exact_scan_datum
#print axioms hs_exact_rows_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
