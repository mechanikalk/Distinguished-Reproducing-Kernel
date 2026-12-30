import RHSingleTransport


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- A path out of a live row ends at a live row. -/
theorem single_live (xu : ContactPath Q a k x u) (xi : Q x i) : ∃ t, Q u t := by
  rcases xu.2 with ⟨blank,_⟩|⟨_,_,_,_,_,t,_,_,_,_,ut⟩
  · exact (blank i xi).elim
  exact ⟨t,ut⟩

theorem single_path_dir (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (xi : Q x i) (uj : Q u j) (xu : Contact.A Q x u) :
    ∀ l, Contact.A Q l x ↔ Contact.A Q l u :=
  fun l => ⟨fun p => local_incidence ((flat x u i j xi uj xu l).mp (local_incidence p)),
    fun p => local_incidence ((flat x u i j xi uj xu l).mpr (local_incidence p))⟩

/-- When a single live input has two outputs, they give the same
    row. Use the same label twice. -/
theorem single_unique (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (xi : Q x i) (xu : ContactPath Q a k x u) (xv : ContactPath Q a k x v) :
    Contact.Row Q u v := by
  apply reach_stable sym resolve
  intro no
  have uv := (xv.1 u).mp ((xu.1 u).mpr (.inl am_refl))
  apply keep x u v i i xu xv _ ⟨i,.inl am_refl,.inl am_refl,xi⟩
  rintro ⟨j,_,_,uj,vj⟩
  exact no (ge_touch (frame_direction.mp uv) uj vj)

/-- If the first input meets the base, the second is only two
    contacts away. Both given outputs must agree with this route. -/
theorem single_near (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v)
    (ax : ∃ d, Q a d ∧ Q x d) :
    ∃ j, Contact.A Q i j ∧ Q u j ∧ Q v j := by
  obtain ⟨d,ad,xd⟩ := ax
  obtain ⟨b,db,kb⟩ := reg _ _ _ _ ad kt ak
  obtain ⟨r,ar',br⟩ := reg _ _ _ _ (sym _ _ xd) (sym _ _ kb) db
  have rb := sym _ _ br
  have one : SharedContact Q a k x r := ⟨ar',d,b,ad,xd,db,kb,rb⟩
  have xr : ContactPath Q a k x r :=
    ⟨single_path_dir flat xi rb ar',.inr ⟨a,k,⟨ak,d,b,ad,ad,db,kb,kb⟩,one⟩⟩
  have ru := single_unique sym resolve keep xi xr xu
  obtain ⟨j,ij,rj⟩ := reg _ _ _ _ xi rb ar'
  obtain ⟨w,zw,jw⟩ := reg _ _ _ _ (sym _ _ zi) (sym _ _ rj) ij
  have wj := sym _ _ jw
  have path : ContactPath Q a k z w :=
    ⟨single_path_dir flat zi wj zw,.inr ⟨x,r,one,zw,i,j,xi,zi,ij,rj,wj⟩⟩
  have wv := single_unique sym resolve keep zi path zv
  exact ⟨j,ij,(ru j).mp rj,(wv j).mp wj⟩

/-- The two long routes can only arise for equal input rows.
    This eliminates failure of a common test without deciding
    whether the base has a common contact with either point. -/
theorem single_far (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v) :
    ¬ ¬ ∃ j, Contact.A Q i j ∧ Q u j ∧ Q v j := by
  intro no
  have ax : Contact.A Q a x :=
    .inr (fun p => no (single_near sym resolve flat reg keep ak kt xi zi xu zv p))
  have az : Contact.A Q a z := by
    right
    intro p
    obtain ⟨j,ij,vj,uj⟩ := single_near sym resolve flat reg keep ak kt zi xi zv xu p
    exact no ⟨j,ij,uj,vj⟩
  have live : ∃ s, Q a s := by
    rcases xu.2 with ⟨blank,_⟩|⟨_,_,⟨_,s,_,hit,_⟩,_⟩
    · exact (blank i xi).elim
    exact ⟨s,hit⟩
  obtain ⟨s,as'⟩ := live
  have xz := (flat _ _ _ _ as' xi ax z).mp az
  have row := ge_touch (frame_direction.mp xz) xi zi
  have xv : ContactPath Q a k x v := by
    refine ⟨fun l => (single_path_dir flat xi zi xz l).trans (zv.1 l),?_⟩
    rcases zv.2 with ⟨blank,_⟩|⟨c,d,one,_,p,q,cp,zp,pq,dq,vq⟩
    · exact (blank i zi).elim
    exact .inr ⟨c,d,one,(zv.1 x).mp xz,p,q,cp,(row p).mpr zp,pq,dq,vq⟩
  apply keep x u v i i xu xv _ ⟨i,.inl am_refl,.inl am_refl,xi⟩
  rintro ⟨j,ij,_,uj,vj⟩
  exact no ⟨j,ij,uj,vj⟩

/-- Construct the test at u first. Any joint witness coincides
    with it. Decidability of a single contact finishes the proof. -/
theorem single_shared (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v) :
    ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  obtain ⟨m,um⟩ := single_live xu xi
  obtain ⟨j,ij,uj⟩ := reg _ _ _ _ xi um ((xu.1 x).mp (.inl am_refl))
  have rel := single_path_dir flat (sym _ _ xi) (sym _ _ uj) ij
  refine ⟨j,fun l => (rel l).mp,uj,?_⟩
  rcases reach_contact sym resolve j v with vj|no
  · exact vj
  exfalso
  apply single_far sym resolve flat reg keep ak kt xi zi xu zv
  rintro ⟨p,ip,up,vp⟩
  have jp := (flat _ _ _ _ (sym _ _ xi) (sym _ _ uj) ij p).mp ip
  have row := ge_touch (frame_direction.mp jp) (sym _ _ uj) (sym _ _ up)
  exact no ((rw_column sym row).mpr vp)

/-- The old two-input law follows before using a marked point,
    either diagonal, a common reading, or the cross reading law. -/
theorem single_gap (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  intro k y t s kt ys off
  obtain ⟨a,ya,keep⟩ := gap k y t s kt ys off
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  exact ⟨a,ya,fun _ _ _ _ _ => single_shared sym resolve
    (single_flat sym resolve gap) (single_transfer sym resolve gap) keep ak kt⟩

#print axioms single_live
#print axioms single_path_dir
#print axioms single_unique
#print axioms single_near
#print axioms single_far
#print axioms single_shared
#print axioms single_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
