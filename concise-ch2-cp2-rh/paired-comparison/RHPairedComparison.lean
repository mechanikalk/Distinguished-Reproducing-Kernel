import RHIncidenceColumns
import RHIncidenceLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P T S : X → X → Prop} {K L : X → X → X → Prop}
variable {e o f s t a b c d u v x y z A B : X}

/-- Name a view by its unit row. The two alternatives are those of the datum. -/
def PCView (Q : X → X → Prop) (e d : X) (T : X → X → Prop) : Prop :=
  (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ ∀ j, T e j ↔ Q d j

/-- A direct cell and a returned cell, joined by the original projection link.
    There is no kernel, scalar product, adjoint, square or weight in the test. -/
def PCReturn (Q : X → X → Prop) (e o : X) (T : X → X → Prop) (a x b y t : X) : Prop :=
  ∃ A B, Contact.A Q e A ∧ Contact.A Q e B ∧
    (∀ S, SameViews Q S → (S a b ↔ S A e)) ∧
    (∀ S, SameViews Q S → (ReadThrough Q T (ReadThrough Q S T) x y ↔ S B e)) ∧
    ActiveLink Q o A B t

theorem pc_view (sol : rax_solution Q e K L) (ee : Q e e) (rd : Aligned Q e d) :
    ∃ T, PCView Q e d T ∧ ∀ U, PCView Q e d U → ∀ i j, T i j ↔ U i j := by
  obtain ⟨⟨_,bare,ret⟩,rows⟩ := polar_local (polar_recover sol ee)
  rcases rows d with live|blank
  · obtain ⟨T,t,ed,one⟩ := pencil_transport bare ret ee (frame_direction.mpr rd) live
    refine ⟨T,⟨.inl t,ed⟩,?_⟩
    rintro U ⟨r|zero,eu⟩
    · exact one U r eu
    obtain ⟨j,hj⟩ := live
    exact (zero e j ((eu j).mpr hj)).elim
  have zero : Origin Q d := fun j dj => blank ⟨j,dj⟩
  refine ⟨fun _ _ => False,⟨.inr (fun _ _ h => h),fun j => ⟨False.elim,zero j⟩⟩,?_⟩
  rintro U ⟨r|none,eu⟩
  · obtain ⟨k,ek⟩ := views_row (views_transpose r) e
    exact (zero k ((eu k).mp ((ek e).mp ee))).elim
  exact fun i j => ⟨False.elim,none i j⟩

theorem pc_row (w : rw_marked Q e o f M D P) (pin : PCView Q e d T)
    (dx : am_mul Q e o d x u) : ∀ j, T x j ↔ Q u j := by
  rcases pin with ⟨t|zero,ed⟩
  · have pair := repeat_paired.mp (views_paired w.1 t)
    obtain ⟨i,xi⟩ := pair.1.1 x
    exact fun j => (xi j).trans (am_congr w (am_of pair ed xi) dx am_refl am_refl j)
  have dz : Origin Q d := fun j dj => zero e j ((ed j).mpr dj)
  have uz := (am_is_zero w).mpr ((am_zero w dx).mpr (.inl ((am_is_zero w).mp dz)))
  exact fun j => ⟨fun h => (zero x j h).elim,fun h => (uz j h).elim⟩

/-- The very same table occurs twice. Its first occurrence reads a row,
    its other occurrence reads a column. This includes the empty table. -/
theorem pc_cross (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L)
    (ee : Q e e) (pin : PCView Q e d T)
    (dc : am_star Q e o d c) (dx : am_mul Q e o d x u) (cy : am_mul Q e o c y v)
    (test : SameViews Q S) :
    ReadThrough Q T (ReadThrough Q S T) x y ↔ S u v := by
  have xu := pc_row w pin dx
  rcases pin.1 with view|zero
  · have col : ∀ i, Q i v ↔ T i y := by
      intro i
      obtain ⟨j,ij,_⟩ := am_total w (am_star_axis w dc) i
      exact (am_adjoint w dc ij cy).symm.trans (pc_row w pin ij y).symm
    exact (views_through (views_product w.1 test view) xu).trans
      (views_through_column test col)
  have blank : Origin Q u := fun j hj => zero x j ((xu j).mpr hj)
  constructor
  · rintro ⟨_,_,j,_,hit⟩
    exact (zero j y hit).elim
  exact fun hit => (polar_quiet (polar_recover sol ee).2.1 blank test hit).elim

/-- The same return acts on every cell by the square. In particular T
    is the witness in the local law for the target d², even at zero. -/
theorem pc_twice (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L)
    (ee : Q e e) (pin : PCView Q e d T) (dd : am_mul Q e o d d z)
    (zx : am_mul Q e o z x u) (test : SameViews Q S) :
    S u y ↔ ReadThrough Q T (ReadThrough Q S T) x y := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  rcases pin.1 with view|silent
  · have live := overlap_uniform_of_entry w.1 ret
    obtain ⟨i,dx,_⟩ := am_total w (ad_axis w dd) x
    obtain ⟨j,di,_⟩ := am_total w (ad_axis w dd) i
    have iu := am_move w di am_refl am_refl (am_congr w (am_compose w dd dx di) zx am_refl am_refl)
    exact ((views_through (views_product w.1 test view) (pc_row w pin dx)).trans
      ((overlap_commute live bare test view i y).trans (views_through test (pc_row w pin iu)))).symm
  have dz : Origin Q d := fun j dj => silent e j ((pin.2 j).mpr dj)
  have zz := (am_zero w dd).mpr (.inl ((am_is_zero w).mp dz))
  have blank := (am_is_zero w).mpr ((am_zero w zx).mpr (.inl zz))
  constructor
  · exact fun hit => (polar_quiet bare blank test hit).elim
  rintro ⟨_,_,j,_,hit⟩
  exact (silent j y hit).elim

/-- Use only the scalar columns permitted by the starting equality.
    This equivalence supplies the target without specifying a square in the test. -/
theorem pc_target (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L)
    (ee : Q e e) (pin : PCView Q e d T) (rd : Aligned Q e d) :
    (Contact.A Q e z ∧ ∀ S, SameViews Q S → ∀ b, Contact.A Q e b →
      (S z b ↔ ReadThrough Q T (ReadThrough Q S T) e b)) ↔ am_mul Q e o d d z := by
  have full : ∀ {h}, am_mul Q e o d d h → ∀ S, SameViews Q S → ∀ b,
      S h b ↔ ReadThrough Q T (ReadThrough Q S T) e b :=
    fun dd _ test _ => pc_twice w sol ee pin dd (am_one_right w (am_closed w dd rd)) test
  constructor
  · rintro ⟨rz,read⟩
    obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
    obtain ⟨h,dd,_⟩ := am_total w rd d
    have zh : Contact.Row Q z h := by
      apply pencil_scalar_eq bare ret ee rz (frame_direction.mpr (am_closed w dd rd))
      intro S test
      have adj := polar_adj bare test
      exact (read _ adj e (frame_direction.mpr am_unit)).trans (full dd _ adj e).symm
    exact am_move w dd am_refl am_refl (am_rev zh)
  intro dd
  exact ⟨frame_direction.mpr (am_closed w dd rd),fun _ test b _ => full dd _ test b⟩

theorem pc_cell (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L) (ee : Q e e) :
    (Contact.A Q e A ∧ ∀ S, SameViews Q S → (S x y ↔ S A e)) ↔ ap_value Q e o x y A := by
  have run := (contact_directions sol ee).2.2.1
  have bare := (polar_recover sol ee).2.1
  apply Iff.trans _ (raw_pair ee run w y x A)
  constructor
  · intro h
    exact raw_of_match w.1 ee run h.1 ((views_match w.1).mpr (fun _ test =>
      h.2 _ (polar_adj bare test)))
  intro h
  exact ⟨h.1,fun _ test => (views_match w.1).mp h.2.1 _ (polar_adj bare test)⟩

theorem pc_link (sol : rax_solution Q e K L) (ee : Q e e) (zero : Origin Q o) :
    ActiveLink Q o A B t ↔ IntrinsicSum Q A B t := by
  have old := opposed_all (axisread_criterion.mp ⟨e,K,L,ee,sol⟩).2
  have links := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  exact (links o A B t).trans (recenter_sum sol ee o A B t zero)

/-- The raw test determines a single output before any use of GraphPair. -/
theorem pc_select (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L)
    (ee : Q e e) (pin : PCView Q e d T) (rd : Aligned Q e d) (a x b y : X) :
    ∃ t, ∀ z, PCReturn Q e o T a x b y z ↔ SameRow Q z t := by
  obtain ⟨c,rc,dc,_⟩ := am_star_total w rd
  obtain ⟨u,dx,_⟩ := am_total w rd x
  obtain ⟨v,cy,_⟩ := am_total w rc y
  obtain ⟨A,ab,ua⟩ := ap_total w a b
  obtain ⟨B,uv,ub⟩ := ap_total w u v
  obtain ⟨t,_,sum,one⟩ := ah_sum w ab.1 uv.1
  have cross := fun {S} (test : SameViews Q S) => pc_cross w sol ee pin dc dx cy test
  refine ⟨t,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,ri,rj,hi,hj,h⟩
    have ia := ua i ((pc_cell w sol ee).mp ⟨ri,hi⟩)
    have jb := ub j ((pc_cell w sol ee).mp ⟨rj,fun S r => (cross r).symm.trans (hj S r)⟩)
    exact one z ((ag_rows w ia jb am_refl).mp ((pc_link sol ee (ra_origin w)).mp h))
  intro zt
  obtain ⟨ra,hA⟩ := (pc_cell w sol ee).mpr ab
  obtain ⟨rb,hB⟩ := (pc_cell w sol ee).mpr uv
  exact ⟨A,B,ra,rb,hA,fun S r => (cross r).trans (hB S r),
    (pc_link sol ee (ra_origin w)).mpr ((ag_rows w am_refl am_refl (am_rev zt)).mp sum)⟩

/-- A table represents the pointwise difference of the two actions. It
    suffices to compare at the unit, and this also covers a blank action. -/
theorem pc_difference (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L)
    (ee : Q e e) (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e)
    (ad : IntrinsicSum Q a d s) {U V : X → X → Prop}
    (su : PCView Q e s U) (av : PCView Q e a V) :
    PCView Q e d T ↔ (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ x, ∃ i j k, (∀ r, V x r ↔ Q i r) ∧ (∀ r, T x r ↔ Q j r) ∧
        (∀ r, U x r ↔ Q k r) ∧ ActiveLink Q o i j k := by
  have ra := az_diff_axis w rs am_unit sa
  have rd := az_diff_axis w ra rs ad
  constructor
  · intro pin
    refine ⟨pin.1,fun x => ?_⟩
    obtain ⟨i,ax,_⟩ := am_total w ra x
    obtain ⟨j,dx,_⟩ := am_total w rd x
    obtain ⟨k,sx,_⟩ := am_total w rs x
    exact ⟨i,j,k,pc_row w av ax,pc_row w pin dx,pc_row w su sx,
      (pc_link sol ee (ra_origin w)).mpr (ad_right w (an_group w) ad ax dx sx)⟩
  rintro ⟨ok,h⟩
  obtain ⟨i,j,k,vi,tj,uk,link⟩ := h e
  have ia : SameRow Q i a := fun r => (vi r).symm.trans (av.2 r)
  have ks : SameRow Q k s := fun r => (uk r).symm.trans (su.2 r)
  have aj := (ag_rows w ia am_refl ks).mp ((pc_link sol ee (ra_origin w)).mp link)
  have jd := (an_group w).cancel aj ad am_refl
  exact ⟨ok,fun r => (tj r).trans (jd r)⟩

/-- Coincidence of the full output relations, including noncanonical names. -/
theorem pc_graph (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rd : Aligned Q e d) (pin : PCView Q e d T) :
    PCReturn Q e o T a x b y t ↔ GraphPair Q e o K L d a x b y t := by
  have read := fun {x y r : X} => hs_decode_pair (x:=x) (y:=y) (a:=r) w k' l' am_refl
  constructor
  · rintro ⟨A,B,rA,rB,h,k,link⟩
    obtain ⟨c,rc,dc,_⟩ := am_star_total w rd
    obtain ⟨u,dx,_⟩ := am_total w rd x
    obtain ⟨v,cy,_⟩ := am_total w rc y
    exact ⟨c,u,v,A,B,dc,dx,cy,read.mp ((pc_cell w sol ee).mp ⟨rA,h⟩),
      read.mp ((pc_cell w sol ee).mp ⟨rB,fun S test =>
        (pc_cross w sol ee pin dc dx cy test).symm.trans (k S test)⟩),
      (pc_link sol ee (ra_origin w)).mp link⟩
  rintro ⟨c,u,v,A,B,dc,dx,cy,h,k,add⟩
  obtain ⟨rA,i⟩ := (pc_cell w sol ee).mpr (read.mpr h)
  obtain ⟨rB,j⟩ := (pc_cell w sol ee).mpr (read.mpr k)
  exact ⟨A,B,rA,rB,i,fun S test => (pc_cross w sol ee pin dc dx cy test).trans (j S test),
    (pc_link sol ee (ra_origin w)).mpr add⟩

/-- Test the same member against every member using only the raw returns. -/
def PCNull (Q : X → X → Prop) (e o : X) (T : X → X → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) : Prop :=
  ∃ φ ρ, R φ ρ ∧ (∃ i, I i ∧ ¬ SameRow Q (φ i) o) ∧
    ∀ ψ σ, R ψ σ → F (fun i => PCReturn Q e o T (ρ i) (φ i) (σ i) (ψ i)) o

theorem pc_null {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
    {R : (α → X) → (α → X) → Prop} (idx : IndexSum Q o I F)
    (law : ∀ a x b y t, PCReturn Q e o T a x b y t ↔ GraphPair Q e o K L d a x b y t) :
    PCNull Q e o T I F R ↔ GraphNull Q e o K L d I F R := by
  constructor
  · rintro ⟨φ,ρ,mem,live,test⟩
    exact ⟨φ,ρ,mem,live,fun ψ σ h =>
      index_map idx (test ψ σ h) (fun _ _ _ => (law _ _ _ _ _).mp)⟩
  rintro ⟨φ,ρ,mem,live,test⟩
  exact ⟨φ,ρ,mem,live,fun ψ σ h =>
    index_map idx (test ψ σ h) (fun _ _ _ => (law _ _ _ _ _).mpr)⟩

/-- Every unit and every position. A single difference action serves every
    cell and every finite relation, fixed before any such test is given. -/
theorem paired_comparison (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∀ s, Contact.A Q e s → ∃ a d U V T,
      ActiveLink Q o s a e ∧ ActiveLink Q o a d s ∧
      PCView Q e s U ∧ PCView Q e a V ∧ PCView Q e d T ∧
      (∀ W, PCView Q e d W → ∀ i j, T i j ↔ W i j) ∧
      (∀ W, PCView Q e d W ↔ (SameViews Q W ∨ ∀ i j, ¬ W i j) ∧
        ∀ x, ∃ i j k, (∀ r, V x r ↔ Q i r) ∧ (∀ r, W x r ↔ Q j r) ∧
          (∀ r, U x r ↔ Q k r) ∧ ActiveLink Q o i j k) ∧
      (∃ h, am_mul Q e o d d h ∧
        (∀ z, (Contact.A Q e z ∧ ∀ S, SameViews Q S → ∀ b, Contact.A Q e b →
          (S z b ↔ ReadThrough Q T (ReadThrough Q S T) e b)) ↔ SameRow Q z h) ∧
        (∀ x, ∃ u, am_mul Q e o h x u ∧ ∀ S, SameViews Q S → ∀ y,
          S u y ↔ ReadThrough Q T (ReadThrough Q S T) x y)) ∧
      (∀ W, PCView Q e d W → ∀ b x c y t,
          (PCReturn Q e o W b x c y t ↔ GraphPair Q e o K L d b x c y t)) ∧
      (∀ b x c y, ∃ t, ∀ z, PCReturn Q e o T b x c y z ↔ SameRow Q z t) ∧
      (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F →
        (PCNull Q e o T I F R ↔ GraphNull Q e o K L d I F R)) ∧
      (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ PCNull Q e o T I F R)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,K₀,L₀,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  intro s hs
  have rs := frame_direction.mp hs
  obtain ⟨a,sa⟩ := (an_group w).reversible.onto s e
  obtain ⟨d,ad⟩ := (an_group w).reversible.onto a s
  have ra := az_diff_axis w rs am_unit sa
  have rd := az_diff_axis w ra rs ad
  obtain ⟨U,su,_⟩ := pc_view sol ee rs
  obtain ⟨V,av,_⟩ := pc_view sol ee ra
  obtain ⟨T,pin,one⟩ := pc_view sol ee rd
  have law := fun {W} (p : PCView Q e d W) (b x c y t : X) =>
    pc_graph (a:=b) (x:=x) (b:=c) (y:=y) (t:=t) w sol ee k' l' rd p
  refine ⟨a,d,U,V,T,(pc_link sol ee (ra_origin w)).mpr sa,(pc_link sol ee (ra_origin w)).mpr ad,
    su,av,pin,one,fun _ => pc_difference w sol ee rs sa ad su av,?_,fun _ p => law p,
    pc_select w sol ee pin rd,fun _ _ _ _ idx => pc_null idx (law pin),?_⟩
  · obtain ⟨h,dd,oneh⟩ := am_total w rd d
    refine ⟨h,dd,fun z => (pc_target w sol ee pin rd).trans
      ⟨oneh z,fun zh => am_move w dd am_refl am_refl (am_rev zh)⟩,?_⟩
    intro x
    obtain ⟨u,hx,_⟩ := am_total w (am_closed w dd rd) x
    exact ⟨u,hx,fun _ test _ => pc_twice w sol ee pin dd hx test⟩
  constructor
  · intro line
    obtain ⟨I,F,r,idx,_,null⟩ := graph_line_witness w k' l' rs sa ad line
    exact ⟨X,I,F,_,idx,(pc_null idx (law pin)).mpr null⟩
  rintro ⟨α,I,F,R,idx,null⟩
  exact graph_null_line w k' l' rs sa ad idx ((pc_null idx (law pin)).mp null)

/-- The constructed table supplies an actual live raw null comparison. -/
theorem paired_comparison_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o s a d : X) (T : X → X → Prop)
      (I : X → Prop) (F : (X → X → Prop) → X → Prop)
      (R : (X → X) → (X → X) → Prop),
      Q e e ∧ Origin Q o ∧ ActiveLink Q o s a e ∧ ActiveLink Q o a d s ∧
      PCView Q e d T ∧ IndexSum Q o I F ∧ PCNull Q e o T I F R := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,h,law,_⟩ := (paired_comparison (polar_recover sol ee)).2 e ee
  obtain ⟨o',_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp h)
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨p,n,_,_,pn,atom⟩ := first_atom w hi
  obtain ⟨s,t,k,Z,rs,st,tk,path,mode⟩ :=
    weak_prime_mode w hi k' l' ((prime_iff_atom w hi).mpr atom) pn
  obtain ⟨_,_,_,_,_,_,nx,yo,left,right,closed⟩ := mode
  have crit := weak_join_line w k' l' rs st tk path path left right nx yo closed
  obtain ⟨b,g,_,_,W,sb,bg,_,_,wg,_⟩ := law s (frame_direction.mpr rs)
  have add := (pc_link h ee zero).mp sb
  have diff := (pc_link h ee zero).mp bg
  have rg := az_diff_axis w (az_diff_axis w rs am_unit add) rs diff
  obtain ⟨I,F,r,idx,_,test⟩ := graph_line_witness w k' l' rs add diff crit
  refine ⟨X,Q,e,o',s,b,g,W,I,F,(fun φ ρ => ∀ j, am_mul Q e o' r (φ j) (ρ j)),ee,ra_origin w,
    (pc_link h ee (ra_origin w)).mpr add,(pc_link h ee (ra_origin w)).mpr diff,wg,idx,?_⟩
  exact (pc_null idx (fun _ _ _ _ _ => pc_graph w h ee k' l' rg wg)).mpr test

#print axioms PCView
#print axioms PCReturn
#print axioms pc_view
#print axioms pc_row
#print axioms pc_cross
#print axioms pc_twice
#print axioms pc_target
#print axioms pc_cell
#print axioms pc_link
#print axioms pc_select
#print axioms pc_difference
#print axioms pc_graph
#print axioms PCNull
#print axioms pc_null
#print axioms paired_comparison
#print axioms paired_comparison_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
