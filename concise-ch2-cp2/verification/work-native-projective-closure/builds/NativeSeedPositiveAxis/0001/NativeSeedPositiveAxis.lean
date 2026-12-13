import NativeSeedPositiveStep

/-! To exclude a self-incidence on the scalar line it suffices that
positive integer labels occur as norms. A negative unit norm would
make the constant zero stream admit a second limit. No nonconstant
sequence of witnesses is constructed. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

def MarkNorms (Q : X → X → Prop) (e f : X) :=
  ∀ a, PositiveMark Q e f a → Represented Q e f a

variable (h : Three Q e f i)
include h

theorem numeral_norm (step : NormStep Q e f) {n : Nat} (num : Numeral Q e f n a) :
    Represented Q e f a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun m => ∀ {b}, Numeral Q e f m b → Represented Q e f b)
    (fun {b} hb => ⟨b,zero_norm h hb⟩) ?_ n num
  rintro _ ih b ⟨a,na,add⟩
  exact step a b (ih na) (p.commute ho add)

theorem mark_norms (step : NormStep Q e f) : MarkNorms Q e f :=
  fun _ ⟨_,num⟩ => numeral_norm h step num

theorem ratio_norm (marks : MarkNorms Q e f) (pos : PositiveRatio Q e f a) :
    Represented Q e f a := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨d,b,hd,hb,m⟩ := pos
  obtain ⟨_,nd⟩ := marks d hd
  obtain ⟨_,nb⟩ := marks b hb
  have nz := h.mark_nonzero hd
  obtain ⟨_,_,_,nt,_,prod⟩ := h.norm_ratio nd (fun o => nz ((norm_origin h nd).mpr o)) nb
  exact ⟨_,PencilMoves.cancel_factor (p.full_rays r pr) nz prod m ▸ nt⟩

theorem code_ratio {C : GaussianCode} (pos : PointPositive Q e f C) :
    ∃ t, PointEncoded Q e f i C t ∧ PositiveRatio Q e f t ∧ Radial Q e t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨⟨o,ho,a,da,n,z,hz,add⟩,j,dj,hj⟩ := pos
  have ha : PositiveMark Q e f a :=
    ⟨n,p.single ho (p.commute ho (p.plus_zero (numeral_radial hz) ho)) add ▸ hz⟩
  obtain ⟨d,hd⟩ := CodeDraw.number h C.den.succ
  have md : PositiveMark Q e f d := ⟨C.den,hd⟩
  obtain ⟨t,rt,m,_⟩ := p.divide pr (numeral_radial hd) (h.mark_nonzero md) add.1
  have ri := PencilMoves.drawn_axis r ⟨.imag,(rfl : i=i)⟩
  exact ⟨t,(encoded_iff_multiplied h).mpr
    ⟨a,j,d,j,a,da,dj,hd,CodeDraw.times_zero h ri hj,p.plus_zero add.1 hj,m⟩,
    ⟨d,a,md,ha,m⟩,rt⟩

/-- A constant stream forces its limit by the addition graph alone. -/
theorem zero_limit (ho : Origin Q o) (lim : PointTends Q e f i (fun _ => o) x) : o=x := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  have rapid := zero_rapid h ho
  have known : PointRapidTo Q e f i (fun _ => o) o :=
    ⟨rapid,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩
  have add := p.plus_zero (zero_axis ho) ho
  exact p.single ho add (h.point.limits.plus known known ⟨rapid,lim⟩ (fun _ => add))

theorem no_negative_unit (marks : MarkNorms Q e f)
    (nx : NormGraph Q e f x a) (neg : Opposite Q e f e a) : False := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho,sum⟩ := neg
  obtain ⟨y,xy⟩ := p.solve ho (norm_input nx) (zero_axis ho)
  have lim : PointTends Q e f i (fun _ => o) y := by
    intro C pos
    obtain ⟨t,enc,ht,rt⟩ := code_ratio h pos
    obtain ⟨b,inc⟩ := p.sum_exists ho (.inl rfl) rt
    obtain ⟨w,nw⟩ := ratio_norm h marks (h.positive_sum h.ratio_unit (.inr ht) inc)
    have ab := p.regroup r pr h.no_box (p.commute ho sum) inc
      (p.commute ho (p.plus_zero rt ho))
    exact ⟨0,fun _ _ => .inr ⟨x,a,w,b,t,p.commute ho xy,nx,nw,ab,enc⟩⟩
  have oy := zero_limit h ho lim
  have xo := p.single ho (p.plus_zero (norm_input nx) (oy ▸ ho)) xy
  have oa := (norm_origin h nx).mpr (xo.symm ▸ ho)
  have eo := p.single ho (p.plus_zero (.inl rfl) oa) sum
  exact p.unit_from_reflection r (eo.symm ▸ ho)

theorem scalar_no_loop (marks : MarkNorms Q e f) (x : X) (rx : Radial Q e x) : ¬ Q x x := by
  intro loop
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,cx⟩ := p.conjugate_exists r rx
  obtain ⟨_,m,neg⟩ := (cx.2.2 x rx).mp loop
  exact no_negative_unit h marks ⟨_,cx,h.drawing_comm m⟩ neg

theorem scalar_definite (marks : MarkNorms Q e f) (g : Pairing Q e f x x a) :
    Origin Q a ↔ Origin Q x :=
  h.radial_iff_definite.mp (scalar_no_loop h marks) x a g

#print axioms MarkNorms
#print axioms mark_norms
#print axioms ratio_norm
#print axioms code_ratio
#print axioms zero_limit
#print axioms no_negative_unit
#print axioms scalar_no_loop
#print axioms scalar_definite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
