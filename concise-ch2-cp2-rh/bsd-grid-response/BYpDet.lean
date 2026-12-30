import BYoBound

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At consecutive steps of one column, z² + p x z and y v + p y²
    both read a y z. Thus a gap b between x z and y² becomes p b
    between y v and z². The four entries may have either sign. -/
theorem byp_step (w : rw_marked Q e o f M D P)
    (px : am_mul Q e o p x k) (ay : am_mul Q e o a y l) (first : IntrinsicSum Q z k l)
    (py : am_mul Q e o p y m) (az : am_mul Q e o a z n) (next : IntrinsicSum Q v m n)
    (xz : am_mul Q e o x z r) (yy : am_mul Q e o y y s) (old : IntrinsicSum Q b r s)
    (pb : am_mul Q e o p b c) (yv : am_mul Q e o y v u) (zz : am_mul Q e o z z t) :
    IntrinsicSum Q c u t := by
  have grp := an_group w
  obtain ⟨R₀,pr,_⟩ := am_total w (ad_axis w px) r
  obtain ⟨S₀,ps,_⟩ := am_total w (ad_axis w px) s
  obtain ⟨Y₀,yz,_⟩ := am_total w (ad_axis w yy) z
  obtain ⟨T₀,atY,_⟩ := am_total w (ad_axis w ay) Y₀
  have left := ad_right w grp first zz (am_compose w px xz pr) (am_compose w ay yz atY)
  have right := ag_distrib w next yv (packet_commute w py yy ps) (packet_commute w az yz atY)
  have change := ag_distrib w old pb pr ps
  obtain ⟨q,cu⟩ := grp.reversible.toProbeSum.total c u
  have qr := defect_assoc w (an_swap w cu) change right
  exact (ag_rows w am_refl am_refl (grp.cancel (an_swap w qr) (an_swap w left) am_refl)).mp cu

/-- For a = p^i, b = p a and c = p b, the original readings satisfy
    F(b)² = b + F(a) F(c). The same prime entry drives every step. -/
theorem byp_det (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (pow : rpow_at Q e o p i a)
    (pa : am_mul Q e o p a b) (pb : am_mul Q e o p b c)
    (ax : BUCoeff Q e o A B h a x) (by' : BUCoeff Q e o A B h b y)
    (cz : BUCoeff Q e o A B h c z) (xz : am_mul Q e o x z r) (yy : am_mul Q e o y y s) :
    IntrinsicSum Q b r s := by
  have data := bu_data w law
  have rp := cd_axis w hp.1
  obtain ⟨u,pu⟩ := data.1 p hp.1 hp.2.1
  refine rpow_induct pow (fun _ d => ∀ b c x y z r s, am_mul Q e o p d b →
    am_mul Q e o p b c → BUCoeff Q e o A B h d x → BUCoeff Q e o A B h b y →
    BUCoeff Q e o A B h c z → am_mul Q e o x z r → am_mul Q e o y y s →
    IntrinsicSum Q b r s) ?_ ?_ b c x y z r s pa pb ax by' cz xz yy
  · intro _ d _ de b c x y z r s pd pb dx by' cz xz yy
    have ex := data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de)
      (bu_start am_refl am_refl) dx
    have eq := am_congr w (am_one_right w rp) pd am_refl (am_rev de)
    have uy := data.2.2 p b u y hp.1 hp.2.1 eq pu by'
    obtain ⟨_,_,px,prod,add⟩ := be_column_pair w law hp keep pu
      (count_move w (count_one w) (am_rev de)) pd pb dx by' cz
    have gb := am_trans (am_congr w px (am_one_right w rp) am_refl (am_rev ex)) eq
    exact (ag_rows w gb (am_congr w am_one_left xz ex am_refl)
      (am_congr w prod yy uy am_refl)).mp (an_swap w add)
  intro _ _ d a prev ih _ pd b c x y z r s pa pb ax by' cz xz yy
  have hd := bmo_count w hp.1 prev
  have nd := bmo_live w hp.2.1 prev
  obtain ⟨g,dg⟩ := data.1 d hd nd
  obtain ⟨j,gy,_⟩ := am_total w (am_star_axis w (whole_real w (data.2.1 d g hd nd dg))) y
  obtain ⟨k,xx,_⟩ := am_total w (ad_axis w xz) x
  obtain ⟨_,_,pg,ux,first⟩ := be_column_pair w law hp keep pu hd pd pa dg ax by'
  obtain ⟨_,_,px,uy,next⟩ := be_column_pair w law hp keep pu (count_mul w hp.1 hd pd)
    pa pb ax by' cz
  exact byp_step w pg ux first px uy next gy xx
    (ih a b g x y j k pd pa dg ax by' gy xx) pa xz yy

#print axioms byp_step
#print axioms byp_det
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
