import BTLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p x i j l k : X}

/-- A zero label comes from the first step of either scan. A live
    label stays in the same scan and its inputs agree or sum to p. -/
theorem bt_label_rows (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (no : ¬ BTRoot Q e o p x) (left : BTLabel Q e o p x i k) :
    ∃ a b, ∀ t, BTLabel Q e o p x t k → SameRow Q a t ∨ SameRow Q b t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨r,b,hr,rp,rr,side⟩ := left
  have hk : rc_count Q e o k := by
    rcases side with ⟨_,bk⟩|⟨_,_,_,_,_,ck⟩
    · exact (residue_counts w hp.1 bk).2
    exact (residue_counts w hp.1 ck).2
  rcases cd_decide w hp.1 hk with pk|pk
  · have blank {u a : X} (hu : rc_count Q e o u) (up : Smaller Q e o u p)
        (uu : am_mul Q e o u u a) (pa : CountDvd Q e o p a) : SameRow Q u o := by
      rcases ro_cases w u with uo|nu
      · exact uo
      exact (fixed_small_nonmultiple w hp.1 hp.2.1 hu nu up ((bhc_square w hp hu uu).mp pa)).elim
    obtain ⟨m,pe⟩ := plus p e
    refine ⟨e,m,?_⟩
    rintro t ⟨u,a,hu,up,uu,(⟨ue,ak⟩|⟨v,c,pu,ve,xa,ck⟩)⟩
    · have uo := blank hu up uu (residue_dvd_transport w hp.1 (residue_symm ak) pk)
      exact .inl ((rc_add_zero w uo).mp (an_swap w ue))
    have pc := residue_dvd_transport w hp.1 (residue_symm ck) pk
    have pa := (count_euclid w hp hx (count_mul w hu hu uu) xa pc).resolve_left px
    have pv := (rc_add_zero w (blank hu up uu pa)).mp pu
    exact .inr (grp.single ((ag_rows w pv am_refl am_refl).mp pe) ve)
  have clash {u a v h c : X} (hu : rc_count Q e o u) (uu : am_mul Q e o u u a)
      (ak : CongruentCount Q e o p a k) (hv : rc_count Q e o v) (vv : am_mul Q e o v v h)
      (xh : am_mul Q e o x h c) (ck : CongruentCount Q e o p c k) : False := by
    have hh := count_mul w hv hv vv
    have hx' := aq_comm w xh (cd_axis w hh)
    have ph : ¬ CountDvd Q e o p h := fun div =>
      pk (residue_dvd_transport w hp.1 ck (cd_trans w div ⟨x,hx,hx'⟩))
    have root : BTRoot Q e o p h := ⟨v,h,hv,vv,residue_refl w hh hp.1 hp.2.1⟩
    exact no ((bt_multiply w hp hh ph hx root hx').mpr
      ⟨u,a,hu,uu,residue_trans w hp.1 ak (residue_symm ck)⟩)
  obtain ⟨s,_,_,rs⟩ := id rp
  have hb := count_mul w hr hr rr
  have roots {v h : X} (hv : rc_count Q e o v) (vp : Smaller Q e o v p)
      (vv : am_mul Q e o v v h) (bh : CongruentCount Q e o p b h) :
      SameRow Q r v ∨ SameRow Q s v := by
    have cube : hs_cube Q e o o o := ⟨o,am_zero_left,am_zero_left⟩
    have ob := (grp.reversible.toProbeSum.zero (ra_origin w) b).1
    have one : BQPoint Q e o p b o r := ⟨o,b,b,cube,ob,rr,residue_refl w hb hp.1 hp.2.1⟩
    have other : BQPoint Q e o p b o v := ⟨o,b,h,cube,ob,vv,bh⟩
    rcases bq_roots w hp (rc_null am_refl) hr hv rp vp one other with rv|sum
    · exact .inl rv
    exact .inr (grp.cancel rs sum am_refl)
  have next {u v a d : X} (ue : IntrinsicSum Q u e a) (ve : IntrinsicSum Q v e d)
      (uv : SameRow Q u v) : SameRow Q a d :=
    grp.single ((ag_rows w uv am_refl am_refl).mp ue) ve
  rcases side with ⟨re,bk⟩|⟨m,c,pr,me,xb,ck⟩
  · obtain ⟨a,se⟩ := plus s e
    refine ⟨i,a,?_⟩
    rintro t ⟨v,h,hv,vp,vv,(⟨ve,hk'⟩|⟨_,_,_,_,xh,dk⟩)⟩
    · rcases roots hv vp vv (residue_trans w hp.1 bk (residue_symm hk')) with rv|sv
      · exact .inl (next re ve rv)
      exact .inr (next se ve sv)
    exact (clash hr rr bk hv vv xh dk).elim
  obtain ⟨u,ps⟩ := plus p s
  obtain ⟨a,ue⟩ := plus u e
  refine ⟨i,a,?_⟩
  rintro t ⟨v,h,hv,vp,vv,(⟨_,hk'⟩|⟨y,_,pv,ye,xh,dk⟩)⟩
  · exact (clash hv vv hk' hr rr xb ck).elim
  have bh := (bw_cancel w hp hx px hb (count_mul w hv hv vv) xb xh).mp
    (residue_trans w hp.1 ck (residue_symm dk))
  rcases roots hv vp vv bh with rv|sv
  · exact .inl (next me ye (grp.single ((ag_rows w am_refl rv am_refl).mp pr) pv))
  exact .inr (next ue ye (grp.single ((ag_rows w am_refl sv am_refl).mp ps) pv))

theorem bt_label_pair (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x) (no : ¬ BTRoot Q e o p x)
    (left : BTLabel Q e o p x i k) (mid : BTLabel Q e o p x j k)
    (right : BTLabel Q e o p x l k) (ij : ¬ SameRow Q i j)
    (il : ¬ SameRow Q i l) (jl : ¬ SameRow Q j l) : False := by
  obtain ⟨a,b,cover⟩ := bt_label_rows w hp hx px no left
  rcases cover i left with ai|bi
  · have bj := (cover j mid).resolve_left (fun aj => ij (am_trans (am_rev ai) aj))
    have bl := (cover l right).resolve_left (fun al => il (am_trans (am_rev ai) al))
    exact jl (am_trans (am_rev bj) bl)
  have aj := (cover j mid).resolve_right (fun bj => ij (am_trans (am_rev bi) bj))
  have al := (cover l right).resolve_right (fun bl => il (am_trans (am_rev bi) bl))
  exact jl (am_trans (am_rev aj) al)

#print axioms bt_label_rows
#print axioms bt_label_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
