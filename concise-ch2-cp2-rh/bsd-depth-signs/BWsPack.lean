import BWsPack1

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

/-- Compare two signed scans. Only an increase needs a payment.
    Distinct source indices cannot spend the same target entry. -/
theorem bws_pack (w : rw_marked Q e o f M D P) {R : X → X → Prop}
    (src : BOData Q e o F) (dst : BOData Q e o G) (out : BOData Q e o H)
    (pos : ∀ j y, rc_count Q e o j → ¬ SameRow Q j o → H j y → rc_count Q e o y)
    (hk : rc_count Q e o k)
    (left : BOScan Q e o F o n x) (right : BOScan Q e o G o n y)
    (other : BOScan Q e o H o m z)
    (map : ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i u → G i v → Within Q e o v u ∨
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j m ∧ R i j ∧
        ∀ a b c d, H j a → am_mul Q e o k u b → am_mul Q e o k v c →
          IntrinsicSum Q b a d → Within Q e o c d)
    (inj : ∀ i j a b, R i a → R j b → SameRow Q a b → SameRow Q i j)
    (kx : am_mul Q e o k x p) (ky : am_mul Q e o k y q)
    (pz : IntrinsicSum Q p z r) : Within Q e o q r := by
  have hn := left (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  have plus := (an_group w).reversible.toProbeSum.total
  have rk := cd_axis w hk
  refine rc_induct hn (fun n => ∀ x y (H : X → X → Prop) z p q r,
    BOScan Q e o F o n x → BOScan Q e o G o n y → BOData Q e o H →
    (∀ j y, rc_count Q e o j → ¬ SameRow Q j o → H j y → rc_count Q e o y) →
    BOScan Q e o H o m z →
    (∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i u → G i v → Within Q e o v u ∨
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j m ∧ R i j ∧
        ∀ a b c d, H j a → am_mul Q e o k u b → am_mul Q e o k v c →
          IntrinsicSum Q b a d → Within Q e o c d) →
    am_mul Q e o k x p → am_mul Q e o k y q → IntrinsicSum Q p z r → Within Q e o q r)
    ?_ ?_ x y H z p q r left right out pos other map kx ky pz
  · intro n no x y H z p q r l g _ nonneg scan _ kx ky pz
    have hz := (biv_seen w scan (fun i v hi ni _ => nonneg i v hi ni)).1
    have po := (am_zero w kx).mpr (.inr (bk_empty w no l))
    have qo := (am_zero w ky).mpr (.inr (bk_empty w no g))
    exact ⟨z,hz,(ag_rows w (am_trans po (am_rev qo)) am_refl am_refl).mp pz⟩
  intro a b ha ih ab x y H z p q r l g values nonneg scan images kx ky pz
  have hb := rc_succ ha ab
  have nb := roc_live w ha ab
  obtain ⟨s,old⟩ := bo_exists w src (rc_null am_refl) ha
  obtain ⟨t,prev⟩ := bo_exists w dst (rc_null am_refl) ha
  obtain ⟨u,bu⟩ := src.1 b hb nb
  obtain ⟨v,bv⟩ := dst.1 b hb nb
  obtain ⟨S,ks,_⟩ := am_total w rk s
  obtain ⟨T,kt,_⟩ := am_total w rk t
  obtain ⟨U,ku,_⟩ := am_total w rk u
  obtain ⟨V,kv,_⟩ := am_total w rk v
  have SU := ag_distrib w (bk_next w src ha ab old bu l) ks ku kx
  have TV := ag_distrib w (bk_next w dst ha ab prev bv g) kt kv ky
  have le : Within Q e o a b := ⟨e,count_one w,ab⟩
  rcases images b u v hb nb (bo_inside w) bu bv with vu|⟨j,hj,nj,jm,bj,charge⟩
  · obtain ⟨D,Sz⟩ := plus S z
    have td := ih s t H z S T D old prev values nonneg scan
      (fun i u v hi ni ia => images i u v hi ni (within_trans w ia le)) ks kt Sz
    exact bds_harmonic_add w td (be_mono w hk vu kv ku) TV (bp_swap w SU pz Sz)
  obtain ⟨I,h,c,keep,pos',rest,jc,hc,away⟩ := bws_pack_drop w values nonneg scan hj nj jm
  obtain ⟨D,Sh⟩ := plus S h
  obtain ⟨E,Uc⟩ := plus U c
  refine bds_harmonic_add w (ih s t I h S T D old prev keep pos' rest ?_ ks kt Sh)
    (charge c U V E jc ku kv Uc) TV (bp_grid w SU hc pz Sh Uc)
  intro i u v hi ni ia iu iv
  rcases images i u v hi ni (within_trans w ia le) iu iv with vu|⟨p,hp,np,pm,ip,paid⟩
  · exact .inl vu
  have ne : ¬ SameRow Q p j := by
    intro pj
    obtain ⟨d,hd,id'⟩ := ia
    exact read_no_back w ⟨e,count_one w,am_one_live w,ab⟩
      ⟨d,hd,(ag_rows w (inj i b p j ip bj pj) am_refl am_refl).mp id'⟩
  exact .inr ⟨p,hp,np,pm,ip,fun a b c d pa => paid a b c d (away p a ne pa)⟩

#print axioms bws_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
