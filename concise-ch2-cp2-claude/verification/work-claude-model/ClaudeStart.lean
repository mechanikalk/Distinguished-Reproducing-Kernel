import NativeIntrinsicBitsEntry
import ClaudePlane

/-! The Hermitian plane satisfies every clause of `Start`. Each clause is discharged by an
explicit map: the coordinate exchange, a unitary taking a point to the unit axis, the unit
translation, the axis dilations and the point reflection. -/

set_option autoImplicit false
namespace Concise.ClaudeModel
open Fld
open Concise.NativeIncidencePlane (Origin Radial Same Corner)
open Concise.NativeIncidenceDiagram.LocalBook (SameRow)
open Concise.NativeIncidenceDiagram.LocalBook.Profile (Bridge)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation (Parallel Slide)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane (ExchangeAxes)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction (Homogeneous)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational (Detects)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
  (DistinctAxis CommonNeighbor WeakPivotMoves WeakSketch Commute Turn ContactUnit Start)

variable {F : Type} [Fld F]

def ad (x y : Pt F) : Pt F := (x.1 + y.1, x.2 + y.2)
def sw (x : Pt F) : Pt F := (x.2, x.1)

theorem sub_eq {a b : F} (p : a + -b = 𝟘) : a = b := by
  have k : a = a + -b + b := by fring
  rw [k, p, zero_add]

theorem add_right_cancel {a b c : F} (p : a + c = b + c) : a = b := by
  rw [addC a c, addC b c] at p
  exact add_cancel p

theorem one_ne_neg_one : (𝟙 : F) ≠ -𝟙 := fun p => by
  have k : (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† = 𝟙 + -𝟙 := by
    have a : (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† = 𝟙 + 𝟙 := by fring
    rw [a]
    exact congrArg (fun t : F => 𝟙 + t) p
  rw [addN] at k
  exact Fld.one_ne_zero (Fld.aniso 𝟙 𝟙 k).1

theorem origin_iff' {x : Pt F} : Origin Q x ↔ x = po := origin_iff

theorem not_origin {x : Pt F} : ¬Origin Q x ↔ x ≠ po :=
  ⟨fun n p => n (origin_iff'.mpr p), fun n p => n (origin_iff'.mp p)⟩

theorem same_iff' {k x y : Pt F} (hk : k ≠ po) : Same Q k x y ↔ h x k = h y k := same_iff hk

theorem Q_symm {a x : Pt F} (p : Q a x) : Q x a := by
  have k : h x a = (h a x)† := by fring [h]
  have p' : h a x = -𝟙 := p
  show h x a = -𝟙
  rw [k, p', cjN, cj1]

theorem h_ad_left (x y k : Pt F) : h (ad x y) k = h x k + h y k := by fring [h, ad]
theorem h_perp (x : Pt F) : h x (perp x) = 𝟘 := by fring [h, perp]
theorem h_perp_det (x u : Pt F) : h u (perp x) = det x u := by fring [h, perp, det]

theorem perp_ne {x : Pt F} (hx : x ≠ po) : perp x ≠ po := fun p => by
  have a : -(x.2†) = 𝟘 := congrArg Prod.fst p
  have b : x.1† = 𝟘 := congrArg Prod.snd p
  have a' : x.2† = 𝟘 := neg_inj (a.trans neg_zero.symm)
  have c : x.1 = 𝟘 := by rw [← cjJ x.1, b, cj0]
  have d : x.2 = 𝟘 := by rw [← cjJ x.2, a', cj0]
  exact hx (pair_eq c d)

/-- A point is determined by its polar partners. -/
theorem row_inj {x y : Pt F} (r : SameRow Q y x) : y = x := by
  rcases decP x po with p | p
  · rw [p]
    exact origin_iff'.mp fun z q => not_Q_po z (by rw [← p]; exact (r z).mp q)
  · obtain ⟨z, hz⟩ := nbr p
    have hz' : h x z = -𝟙 := hz
    have q1 : h y z = -𝟙 := (r z).mpr hz
    have q2 : h y (ad z (perp x)) = -𝟙 := (r _).mpr (by
      show h x (ad z (perp x)) = -𝟙
      have a : h x (ad z (perp x)) = h x z + h x (perp x) := by fring [h, ad]
      rw [a, h_perp, add0, hz'])
    have a : h y (ad z (perp x)) = h y z + h y (perp x) := by fring [h, ad]
    rw [a, q1, h_perp_det] at q2
    have d0 : det x y = 𝟘 := add_cancel (q2.trans (add0 _).symm)
    obtain ⟨c, hc⟩ := dep p d0
    rw [hc, h_sm_left, hz'] at q1
    have k : c * -𝟙 = -c := by fring
    have c1 : c = 𝟙 := neg_inj (k.symm.trans q1)
    rw [hc, c1]
    exact pair_eq (one_mul _) (one_mul _)

theorem parallel_of {M : Pt F → Pt F → Prop} (tot : ∀ x, ∃ y, M x y) (onto : ∀ y, ∃ x, M x y)
    (cmp : ∀ {k x y u v : Pt F}, M x u → M y v → (h x k = h y k ↔ h u k = h v k)) :
    Parallel Q M :=
  ⟨tot, onto, fun nk a b =>
    ((same_iff' (not_origin.mp nk)).trans (cmp a b)).trans (same_iff' (not_origin.mp nk)).symm⟩

theorem par_h {M : Pt F → Pt F → Prop} (P : Parallel Q M) {k x y u v : Pt F} (hk : k ≠ po)
    (a : M x u) (b : M y v) : h x k = h y k ↔ h u k = h v k :=
  ((same_iff' hk).symm.trans (P.compare (not_origin.mpr hk) a b)).trans (same_iff' hk)

theorem par_fun {M : Pt F → Pt F → Prop} (P : Parallel Q M) {x u v : Pt F}
    (a : M x u) (b : M x v) : u = v := by
  have p := (par_h P pe_ne a b).mp rfl
  have q := (par_h P pf_ne a b).mp rfl
  rw [h_pe, h_pe] at p
  rw [h_pf, h_pf] at q
  exact pair_eq p q

theorem scale_parallel {c : F} (hc : c ≠ 𝟘) : Parallel Q (fun x y : Pt F => y = sm c x) := by
  obtain ⟨j, hj⟩ : ∃ j, c * j = 𝟙 := ⟨_, mulI hc⟩
  refine parallel_of (fun x => ⟨_, rfl⟩) (fun y => ⟨sm j y, pair_eq ?_ ?_⟩) ?_
  · have a : c * (j * y.1) = c * j * y.1 := by fring
    exact (a.trans (by rw [hj, one_mul])).symm
  · have a : c * (j * y.2) = c * j * y.2 := by fring
    exact (a.trans (by rw [hj, one_mul])).symm
  · intro k x y u v a b
    rw [a, b, h_sm_left, h_sm_left]
    exact ⟨fun p => by rw [p], fun p => mul_cancel hc p⟩

theorem par_det {M : Pt F → Pt F → Prop} (P : Parallel Q M) (m0 : M po po) {x u : Pt F}
    (m : M x u) : det x u = 𝟘 := by
  rcases decP x po with p | p
  · rw [p]; fring [det, po]
  · have a : h x (perp x) = h po (perp x) := by rw [h_perp, h_po]
    have b := (par_h P (perp_ne p) m m0).mp a
    rw [h_perp_det, h_po] at b
    exact b

theorem par_const {M : Pt F → Pt F → Prop} (P : Parallel Q M) {x y u v : Pt F} {c d : F}
    (m1 : M x u) (m2 : M y v) (e1 : u = sm c x) (e2 : v = sm d y) (hd : det x y ≠ 𝟘) : c = d := by
  have dn : ((x.1 + -y.1, x.2 + -y.2) : Pt F) ≠ po := fun p => by
    have a : x.1 = y.1 := sub_eq (congrArg Prod.fst p)
    have b : x.2 = y.2 := sub_eq (congrArg Prod.snd p)
    apply hd
    show x.1 * y.2 + -(x.2 * y.1) = 𝟘
    rw [a, b]; fring
  have a : h x (perp (x.1 + -y.1, x.2 + -y.2)) = h y (perp (x.1 + -y.1, x.2 + -y.2)) := by
    fring [h, perp]
  have b := (par_h P (perp_ne dn) m1 m2).mp a
  rw [e1, e2, h_sm_left, h_sm_left, ← a] at b
  have k : h x (perp (x.1 + -y.1, x.2 + -y.2)) = det x y := by fring [h, perp, det]
  rw [k, mulC c, mulC d] at b
  exact mul_cancel hd b

/-- A parallel relation fixing the origin is a dilation. -/
theorem par_scal {M : Pt F → Pt F → Prop} (P : Parallel Q M) (m0 : M po po) :
    ∃ c, ∀ x u, M x u → u = sm c x := by
  obtain ⟨ue, he⟩ := P.total pe
  obtain ⟨c, hc⟩ := dep pe_ne (par_det P m0 he)
  obtain ⟨uf, hf⟩ := P.total pf
  obtain ⟨c', hc'⟩ := dep pf_ne (par_det P m0 hf)
  have ef : det (pe : Pt F) pf ≠ 𝟘 := by
    have a : det (pe : Pt F) pf = 𝟙 := by fring [det, pe, pf]
    rw [a]; exact Fld.one_ne_zero
  have cc : c = c' := par_const P he hf hc hc' ef
  refine ⟨c, fun x u m => ?_⟩
  rcases decP x po with p | p
  · rw [p] at m ⊢
    rw [par_fun P m m0]
    exact pair_eq (mul_zero c).symm (mul_zero c).symm
  · obtain ⟨d, hd⟩ := dep p (par_det P m0 m)
    rcases Fld.dec (det pe x) 𝟘 with q | q
    · have x2 : x.2 = 𝟘 := by
        have a : det pe x = x.2 := by fring [det, pe]
        exact a.symm.trans q
      have x1 : x.1 ≠ 𝟘 := fun a => p (pair_eq a x2)
      have fx : det pf x ≠ 𝟘 := by
        have a : det pf x = -x.1 := by fring [det, pf]
        rw [a]
        exact fun b => x1 (neg_inj (b.trans neg_zero.symm))
      rw [hd, ← par_const P hf m hc' hd fx, cc]
    · rw [hd, ← par_const P he m hc hd q]

theorem model_commute : Commute (Q : Pt F → Pt F → Prop) := by
  intro o' ho M N PM PN mo no x a b u v m1 n1 m2 n2
  rw [origin_iff'.mp ho] at mo no
  obtain ⟨c, hc⟩ := par_scal PM mo
  obtain ⟨d, hd⟩ := par_scal PN no
  have k : u = v := by
    rw [hc _ _ m2, hd _ _ n2, hc _ _ m1, hd _ _ n1]
    exact pair_eq (by fring [sm]) (by fring [sm])
  rw [k]
  exact fun z => Iff.rfl

theorem model_contact : ContactUnit (Q : Pt F → Pt F → Prop) pe := by
  have nn (x : Pt F) : sm (-𝟙) (sm (-𝟙) x) = x := pair_eq (by fring [sm]) (by fring [sm])
  have q1 : Q (pe : Pt F) (sm (-𝟙) pe) := by
    show h pe (sm (-𝟙) pe) = -𝟙
    fring [h, sm, pe]
  refine ⟨fun x y => y = sm (-𝟙) x, sm (-𝟙) pe, ⟨scale_parallel neg_one_ne_zero, ⟨po, origin_iff'.mpr rfl,
    pair_eq (mul_zero _).symm (mul_zero _).symm⟩, ?_, ?_⟩, rfl, q1⟩
  · intro x y z a b
    rw [b, a, nn]
    exact fun z => Iff.rfl
  · intro H
    have q2 : h (sm (-𝟙) pe) (sm (-𝟙) (pe : Pt F)) = -𝟙 := (H pe _ rfl _).mp q1
    have a : h (sm (-𝟙) pe) (sm (-𝟙) (pe : Pt F)) = 𝟙 := by fring [h, sm, pe]
    exact one_ne_neg_one (a.symm.trans q2)

theorem model_detect : Detects (Q : Pt F → Pt F → Prop) pe pf := by
  intro x H
  have key (k : Pt F) (r : ∀ c, Radial Q k (sm c k)) (hk : Radial Q pe k ∨ Radial Q pf k → True)
      (use : ∀ c, ¬Q x (sm c k)) : h x k = 𝟘 := by
    rcases Fld.dec (h x k) 𝟘 with p | p
    · exact p
    · obtain ⟨j, hj⟩ : ∃ j, h x k * j = 𝟙 := ⟨_, mulI p⟩
      refine absurd ?_ (use ((-j)†))
      show h x (sm ((-j)†) k) = -𝟙
      have a : h x (sm ((-j)†) k) = -(h x k * j) := by rw [h_sm_right]; fring
      rw [a, hj]
  have a := key pe (fun c => radial_sm c pe) (fun _ => trivial)
    (fun c => H _ (.inl (radial_sm c pe)))
  have b := key pf (fun c => radial_sm c pf) (fun _ => trivial)
    (fun c => H _ (.inr (radial_sm c pf)))
  rw [h_pe] at a
  rw [h_pf] at b
  exact origin_iff'.mpr (pair_eq a b)

theorem model_exchange : ExchangeAxes (Q : Pt F → Pt F → Prop) pe pf := by
  refine ⟨fun x y => y = sw x, ⟨fun x => ⟨_, rfl⟩, fun y => ⟨sw y, rfl⟩, ?_⟩, rfl, rfl, ?_⟩
  · intro x y p q a b
    have k : h (sw x) (sw y) = h x y := by fring [h, sw]
    show h x y = -𝟙 ↔ h p q = -𝟙
    rw [a, b, k]
  · intro k x c r
    have k1 : h pe pe = h k pe := (same_iff' pe_ne).mp c.1
    have k2 : h pf pf = h k pf := (same_iff' pf_ne).mp c.2
    rw [h_pe, h_pe] at k1
    rw [h_pf, h_pf] at k2
    have d : det k x = 𝟘 := radial_det r
    have d' : k.1 * x.2 + -(k.2 * x.1) = 𝟘 := d
    rw [← k1, ← k2] at d'
    have d2 : x.2 + -x.1 = 𝟘 := by
      have a : x.2 + -x.1 = (pe : Pt F).1 * x.2 + -((pf : Pt F).2 * x.1) := by fring [pe, pf]
      exact a.trans d'
    have e2 : x.2 = x.1 := sub_eq d2
    exact pair_eq e2.symm e2

def rot (x : Pt F) (u v : F) (z : Pt F) : Pt F :=
  ((z.1 * x.1† + z.2 * x.2†) * v, (z.1 * x.2 + -(z.2 * x.1)) * u)
def rotInv (x : Pt F) (u v : F) (y : Pt F) : Pt F :=
  (y.1 * x.1 * u + y.2 * x.2† * v, y.1 * x.2 * u + -(y.2 * x.1† * v))

theorem rot_unitary (x z w : Pt F) {u v : F} (eu : u† = v) (ev : v† = u) :
    h (rot x u v z) (rot x u v w) = h z w * (h x x * (u * v)) := by
  have a : h (rot x u v z) (rot x u v w) =
      (z.1 * x.1† + z.2 * x.2†) * (w.1 * x.1† + w.2 * x.2†)† * (v * v†) +
      (z.1 * x.2 + -(z.2 * x.1)) * (w.1 * x.2 + -(w.2 * x.1))† * (u * u†) := by fring [h, rot]
  rw [a, ev, eu]
  fring [h]

theorem model_orbits : Homogeneous (Q : Pt F → Pt F → Prop) pe := by
  intro x
  rcases decP x po with p | p
  · refine ⟨fun a b => b = a, po, ⟨fun a => ⟨a, rfl⟩, fun b => ⟨b, rfl⟩, ?_⟩, p.symm,
      .inr fun ⟨z, _, b⟩ => not_Q_po z b, fun z a n => n (p.trans a)⟩
    intro a b c d ac bd
    rw [ac, bd]
  · obtain ⟨t, ht⟩ := Fld.pyth x.1 x.2
    have ht' : t * t† = h x x := ht
    have t0 : t ≠ 𝟘 := fun a => norm_ne p (by rw [← ht', a, zero_mul])
    obtain ⟨u, hu⟩ : ∃ u, t * u = 𝟙 := ⟨_, mulI t0⟩
    obtain ⟨v, hv⟩ : ∃ v, t† * v = 𝟙 := ⟨_, mulI (cj_ne t0)⟩
    have ev : v† = u := by
      have a : (t† * v)† = 𝟙 := by rw [hv, cj1]
      rw [cjM, cjJ] at a
      exact mul_cancel t0 (a.trans hu.symm)
    have eu : u† = v := by rw [← ev, cjJ]
    have one : h x x * (u * v) = 𝟙 := by
      have a : t * t† * (u * v) = t * u * (t† * v) := by fring
      rw [← ht', a, hu, hv, mul1]
    have uni (z w : Pt F) : h (rot x u v z) (rot x u v w) = h z w := by
      rw [rot_unitary x z w eu ev, one, mul1]
    have right (y : Pt F) : rot x u v (rotInv x u v y) = y := by
      refine pair_eq ?_ ?_
      · have a : ((rotInv x u v y).1 * x.1† + (rotInv x u v y).2 * x.2†) * v =
            y.1 * (h x x * (u * v)) := by fring [h, rotInv]
        rw [a, one, mul1]
      · have a : ((rotInv x u v y).1 * x.2 + -((rotInv x u v y).2 * x.1)) * u =
            y.2 * (h x x * (u * v)) := by fring [h, rotInv]
        rw [a, one, mul1]
    have left (z : Pt F) : rotInv x u v (rot x u v z) = z := by
      refine pair_eq ?_ ?_
      · have a : (rot x u v z).1 * x.1 * u + (rot x u v z).2 * x.2† * v =
            z.1 * (h x x * (u * v)) := by fring [h, rot]
        rw [a, one, mul1]
      · have a : (rot x u v z).1 * x.2 * u + -((rot x u v z).2 * x.1† * v) =
            z.2 * (h x x * (u * v)) := by fring [h, rot]
        rw [a, one, mul1]
    have img : sm t pe = rot x u v x := by
      refine pair_eq ?_ ?_
      · have a : (x.1 * x.1† + x.2 * x.2†) * v = h x x * v := rfl
        have b : t * t† * v = t * (pe : Pt F).1 * (t† * v) := by fring [pe]
        rw [a, ← ht', b, hv, mul1]
      · fring [pe]
    refine ⟨fun z y => y = rot x u v z, sm t pe, ⟨fun z => ⟨_, rfl⟩, fun y => ⟨_, (right y).symm⟩, ?_⟩,
      img, radial_sm t pe, fun z a n => n ?_⟩
    · intro a b c d ac bd
      show h a b = -𝟙 ↔ h c d = -𝟙
      rw [ac, bd, uni]
    · rw [← left x, ← left z, ← a, ← img]

theorem model_slide : ∃ M, Slide (Q : Pt F → Pt F → Prop) pf M ∧ M po pe := by
  refine ⟨fun x y => y = ad x pe, ⟨parallel_of (fun x => ⟨_, rfl⟩)
    (fun y => ⟨(y.1 + -𝟙, y.2), pair_eq (by fring [pe]) (by fring [pe])⟩) ?_, ?_⟩,
    pair_eq (by fring [po, pe]) (by fring [po, pe])⟩
  · intro k x y u v a b
    rw [a, b, h_ad_left, h_ad_left]
    exact ⟨fun p => by rw [p], add_right_cancel⟩
  · intro x y a
    rw [a]
    refine (same_iff' pf_ne).mpr ?_
    rw [h_pf, h_pf]
    fring [ad, pe]

theorem model_read (x : Pt F) : ∃ a, Radial Q pe a ∧ Same Q pe a x := by
  refine ⟨sm x.1 pe, radial_sm _ pe, (same_iff' pe_ne).mpr ?_⟩
  rw [h_pe, h_pe]
  fring [sm, pe]

theorem model_move : WeakPivotMoves (Q : Pt F → Pt F → Prop) pe po := by
  intro a r na
  obtain ⟨c, hc⟩ := dep pe_ne (radial_det r)
  have c0 : c ≠ 𝟘 := fun z => not_origin.mp na (by
    rw [hc, z]; exact pair_eq (zero_mul _) (zero_mul _))
  obtain ⟨j, hj⟩ : ∃ j, c * j = 𝟙 := ⟨_, mulI c0⟩
  refine ⟨fun x y => y = sm c x, scale_parallel c0, pair_eq (mul_zero c).symm (mul_zero c).symm,
    hc, fun x y m => ?_⟩
  have fwd (t : Pt F) (k : Pt F) : h (sm c k) (sm (j†) t) = h k t := by
    have a : h (sm c k) (sm (j†) t) = c * j * h k t := by rw [h_sm_left, h_sm_right]; fring
    rw [a, hj, one_mul]
  have bwd (t : Pt F) (k : Pt F) : h k (sm (c†) t) = h (sm c k) t := by
    rw [h_sm_left, h_sm_right, cjJ]
  have e : CommonNeighbor Q pe x ↔ CommonNeighbor Q a y := by
    rw [m, hc]
    constructor
    · rintro ⟨t, p, q⟩
      exact ⟨sm (j†) t, (fwd t pe).trans p, (fwd t x).trans q⟩
    · rintro ⟨t, p, q⟩
      exact ⟨sm (c†) t, (bwd t pe).trans p, (bwd t x).trans q⟩
  exact ⟨fun n q => n (e.mpr q), fun n q => n (e.mp q)⟩

theorem model_sketch : WeakSketch (Q : Pt F → Pt F → Prop) pe pf po :=
  ⟨origin_iff'.mpr rfl, not_origin.mpr pe_ne, fun _ => Q_symm, fun _ => row_inj, model_detect,
    model_exchange, model_orbits, model_slide, model_read, model_move⟩

/-- The Hermitian plane over any such field satisfies the primitive start conditions. -/
theorem model_start : Start (Q : Pt F → Pt F → Prop) pe pf po :=
  ⟨model_sketch, model_commute, model_contact⟩

#print axioms row_inj
#print axioms par_scal
#print axioms model_commute
#print axioms model_contact
#print axioms model_detect
#print axioms model_exchange
#print axioms model_orbits
#print axioms model_slide
#print axioms model_read
#print axioms model_move
#print axioms model_start
end Concise.ClaudeModel
