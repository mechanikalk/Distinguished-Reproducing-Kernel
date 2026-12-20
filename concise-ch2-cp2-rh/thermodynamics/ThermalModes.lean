import ThermalMeanOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The two trial readings must pass the measured width comparison
    at every shell. Z is their difference. No formula for a total or
    for its variation across counts enters this definition. -/
def ModeReading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b Y B Z : X) : Prop :=
  ∃ r s n j m i k l, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    IntrinsicSum Q b b n ∧ IntrinsicSum Q n n j ∧ IntrinsicSum Q j n m ∧
    am_mul Q e o s a i ∧ WidthUnits Q e o e n n ∧
    WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
    (∀ x y q R S V, WeightedStep Q e o K L a b x y q R S V →
      WidthMatch Q e o k l n Y B R S V) ∧ IntrinsicSum Q Z B Y

theorem thermal_unit_loss_iff (w : rw_marked Q e o f M D P)
    (ci : rc_count Q e o i) (cm : rc_count Q e o m) :
    WidthLoss Q e o e i m k ↔ IntrinsicSum Q m k i := by
  constructor
  · rintro ⟨I,C,wi,wc,ck⟩
    exact (ag_rows w (thermal_width_at_unit w am_refl wc) am_refl
      (thermal_width_at_unit w am_refl wi)).mp ck
  exact fun mk => ⟨i,m,thermal_width_count w ci,thermal_width_count w cm,mk⟩

/-- The whole measured comparison reduces to two products,
    independently of representatives of the counts and rates. -/
theorem thermal_modes_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i) :
    ModeReading Q e o K L a b Y B Z ↔
      am_mul Q e o k Y n ∧ am_mul Q e o l B n ∧ IntrinsicSum Q Z B Y := by
  have cn := count_add w cb cb bb
  have cj := count_add w cn cn nn
  have cm := count_add w cj cn jn
  have ci := count_mul w (rc_succ (rc_succ (count_one w) two) three) ca sa
  constructor
  · rintro ⟨r',s',n',j',m',i',k₁,l₁,er,rs,bn,nj,jm,si,_,wk,wl,all,zb⟩
    have rr := (an_group w).single er two
    have ss := (an_group w).single ((ag_rows w rr am_refl am_refl).mp rs) three
    have nn' := (an_group w).single bn bb
    have jj := (an_group w).single ((ag_rows w nn' nn' am_refl).mp nj) nn
    have mm := (an_group w).single ((ag_rows w jj nn' am_refl).mp jm) jn
    have ii := am_congr w si sa ss am_refl
    have ci' := count_move w ci (am_rev ii)
    have mk' := (thermal_unit_loss_iff w ci' (count_move w cm (am_rev mm))).mp wk
    have jl' := (thermal_unit_loss_iff w ci' (count_move w cj (am_rev jj))).mp wl
    have kk := (an_group w).cancel ((ag_rows w mm am_refl ii).mp mk') mk am_refl
    have ll := (an_group w).cancel ((ag_rows w jj am_refl ii).mp jl') jl am_refl
    obtain ⟨_,_,_,_,_,_,_,_,tests⟩ := thermal_all_tests w k' l' ca cb nb k₁ l₁ n'
    obtain ⟨ky,lb⟩ := (tests Y B).2.mp all
    exact ⟨am_move w ky kk am_refl nn',am_move w lb ll am_refl nn',zb⟩
  rintro ⟨ky,lb,zb⟩
  obtain ⟨_,_,_,_,_,_,_,_,tests⟩ := thermal_all_tests w k' l' ca cb nb k l n
  exact ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,thermal_width_count w cn,
    (thermal_unit_loss_iff w ci cm).mpr mk,(thermal_unit_loss_iff w ci cj).mpr jl,
    (tests Y B).2.mpr ⟨ky,lb⟩,zb⟩

/-- The difference of the two selected readings is also their
    product, with no extra normalization. -/
theorem thermal_modes (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (kn : IntrinsicSum Q k n l) (pn : ro_positive Q e o n) (pk : ro_positive Q e o k) :
    ∃ Y B Z, ModeReading Q e o K L a b Y B Z ∧
      ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
      am_mul Q e o k Y n ∧ am_mul Q e o l B n ∧ am_mul Q e o Y B Z ∧
      ∀ y b' z, ModeReading Q e o K L a b y b' z ↔
        SameRow Q y Y ∧ SameRow Q b' B ∧ SameRow Q z Z := by
  have iff := fun y b' z => thermal_modes_iff (Y:=y) (B:=b') (Z:=z)
    w k' l' ca cb nb two three bb nn jn sa mk jl
  obtain ⟨Y,B,Z,g,t,py,pb,pz,zb,ky,lb,kl,nn',gz,only⟩ := (thermal_totals w pn kn).2.2 pk
  have pg := ro_times w pk (ro_rise w pk.1 pn kn) kl
  obtain ⟨h,yb,_⟩ := am_total w (am_star_axis w (ro_self w py.1)) B
  have hz := (am_cancel w pg.2 (aq_quad w ky lb kl yb nn') gz).mpr am_refl
  refine ⟨Y,B,Z,(iff Y B Z).mpr ⟨ky,lb,zb⟩,py,pb,pz,ky,lb,
    am_move w yb am_refl am_refl hz,?_⟩
  intro y b' z
  constructor
  · intro reading
    obtain ⟨y',b'',sum⟩ := (iff y b' z).mp reading
    exact (only y b' z sum).mp ⟨y',b''⟩
  rintro ⟨yy,bb',zz⟩
  exact (iff y b' z).mpr ⟨am_move w ky am_refl (am_rev yy) am_refl,
    am_move w lb am_refl (am_rev bb') am_refl,(ag_rows w zz bb' yy).mpr zb⟩

#print axioms ModeReading
#print axioms thermal_unit_loss_iff
#print axioms thermal_modes_iff
#print axioms thermal_modes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
