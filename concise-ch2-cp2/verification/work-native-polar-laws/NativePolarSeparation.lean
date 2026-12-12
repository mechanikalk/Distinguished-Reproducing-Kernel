import NativePolarReciprocal
import NativePolarCoordinates

/-! For the compact sign, the Gram determinant on finite readings
is the sum of the squared norms of the two coordinate differences
and the remaining minor. Thus equality of the limiting products
forces agreement of each coordinate sequence. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Origin Grid Pairing Times Plus Conjugate)
open NativeCauchyScalars (Sequence Equivalent sequenceMul sequenceAdd sequenceStar sequenceConstant sequenceNeg)
open NativeGaussianRational (Scalar norm star ofRat norm_nonneg)

private def form (a b c d : Scalar) := 1 + (a * star c + b * star d)

private theorem self_star (a b : Scalar) : star (form a b a b) = form a b a b := by
  have sa (x y : Scalar) : star (x+y) = star x + star y := NativeGaussianRational.star_add x y
  have sm (x y : Scalar) : star (x*y) = star x * star y := NativeGaussianRational.star_mul x y
  have so : star 1 = 1 := NativeGaussianRational.star_one
  simp only [form,sa,sm,so,NativeGaussianRational.star_involutive]
  grind only

private theorem gram (a b c d : Scalar) :
    form a b a b * form c d c d - form a b c d * star (form a b c d) =
      ofRat (norm (a-c) + norm (b-d) + norm (a*d-b*c)) := by
  have sa (x y : Scalar) : star (x+y) = star x + star y := NativeGaussianRational.star_add x y
  have sm (x y : Scalar) : star (x*y) = star x * star y := NativeGaussianRational.star_mul x y
  have ss (x y : Scalar) : star (x-y) = star x - star y := by
    change star (x + -y) = star x + -(star y)
    exact (sa x (-y)).trans (congrArg (star x + ·) (NativeGaussianRational.star_neg y))
  have so : star 1 = 1 := NativeGaussianRational.star_one
  have sq (x : Scalar) : x * star x = ofRat (norm x) :=
    (NativeGaussianRational.mul_comm x _).trans (NativeGaussianRational.star_mul_self x)
  calc
    _ = (a-c)*star (a-c) + (b-d)*star (b-d) +
        (a*d-b*c)*star (a*d-b*c) := by
      simp only [form,sa,sm,ss,so,NativeGaussianRational.star_involutive]
      grind only
    _ = _ := by
      rw [sq,sq,sq]
      apply Scalar.ext
      · rfl
      · change (0 : Rat)+0+0=0
        grind only

private theorem gram_small (a b c d : Scalar) {ε : Rat} (he : 0 < ε)
    (small : norm (form a b a b * form c d c d - form a b c d * star (form a b c d)) < ε*ε) :
    norm (a-c) < ε ∧ norm (b-d) < ε := by
  rw [gram] at small
  let s := norm (a-c) + norm (b-d) + norm (a*d-b*c)
  change s*s+0*0 < ε*ε at small
  have lt : s < ε := by
    apply Classical.byContradiction
    intro bad
    have es : ε ≤ s := by grind only
    have le := Rat.mul_le_mul_of_nonneg_right es (Rat.le_of_lt he)
    have le' := Rat.mul_le_mul_of_nonneg_left es (Rat.le_trans (Rat.le_of_lt he) es)
    grind only
  have ha := norm_nonneg (a-c)
  have hb := norm_nonneg (b-d)
  have hd := norm_nonneg (a*d-b*c)
  unfold s at lt
  grind only

def pairSequence (a b c d : Sequence) :=
  sequenceAdd (sequenceMul a (sequenceStar c)) (sequenceMul b (sequenceStar d))

def formSequence (s : Bool) (a b c d : Sequence) :=
  let t := pairSequence a b c d
  sequenceAdd (sequenceConstant 1) (if s then t else sequenceNeg t)

private theorem gram_limit (a b c d : Sequence)
    (he : Equivalent (sequenceMul (formSequence true a b a b) (formSequence true c d c d)).values
      (sequenceMul (formSequence true a b c d) (sequenceStar (formSequence true a b c d))).values) :
    Equivalent a.values c.values ∧ Equivalent b.values d.values := by
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := he _ (Rat.mul_pos hε hε)
    exact ⟨N,fun n hn => (gram_small (a.values n) (b.values n) (c.values n) (d.values n)
      hε (hN n hn)).1⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := he _ (Rat.mul_pos hε hε)
    exact ⟨N,fun n hn => (gram_small (a.values n) (b.values n) (c.values n) (d.values n)
      hε (hN n hn)).2⟩

variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d : X}
variable {A B C D : Sequence} {s : Bool}
variable (h : Three Q e f i)
include h

theorem Three.track_product (ta : Tracks Q e f i A a) (tb : Tracks Q e f i B b)
    (m : Times Q e f a b z) : Tracks Q e f i (sequenceMul A B) z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,t,k⟩ := h.track_mul ta tb
  exact (p.full_rays r pr).single k m ▸ t

theorem Three.track_conjugate (ta : Tracks Q e f i A a) (k : Conjugate Q e f a b) :
    Tracks Q e f i (sequenceStar A) b := by
  obtain ⟨_,p,r,_⟩ := h.ground
  obtain ⟨_,t,g⟩ := h.track_star ta
  exact r.functional p.grid r.origin p.make g k ▸ t

theorem Three.track_pairing (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (ta : Tracks Q e f i A a) (tb : Tracks Q e f i B b)
    (tc : Tracks Q e f i C c) (td : Tracks Q e f i D d) (m : Pairing Q e f x y z) :
    Tracks Q e f i (pairSequence A B C D) z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨j,tj,cj⟩ := h.track_star tc
  obtain ⟨k,tk,dk⟩ := h.track_star td
  obtain ⟨u,tu,mu⟩ := h.track_mul ta tj
  obtain ⟨v,tv,mv⟩ := h.track_mul tb tk
  obtain ⟨w,tw,add⟩ := h.track_add tu tv
  have g : Pairing Q e f x y w := ⟨a,b,c,d,j,k,u,v,gx,gy,cj,dk,mu,mv,add⟩
  exact p.pairing_unique r pr g m ▸ tw

theorem Three.track_form (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (ta : Tracks Q e f i A a) (tb : Tracks Q e f i B b)
    (tc : Tracks Q e f i C c) (td : Tracks Q e f i D d) (m : SignedForm Q e f s x y z) :
    Tracks Q e f i (formSequence s A B C D) z := by
  obtain ⟨_,p,r,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨v,hv,add⟩ := m
  have tv := h.track_pairing gx gy ta tb tc td hv
  cases s with
  | true =>
    obtain ⟨_,tw,hw⟩ := h.track_add Written.one.tracks tv
    exact p.single ho hw add ▸ tw
  | false =>
    let t := pairSequence A B C D
    obtain ⟨w,tw⟩ := h.track_total (formSequence false A B C D)
    obtain ⟨u,tu,hu⟩ := h.track_add tv tw
    have ue : u=e := h.track_unique tu Written.one.tracks (fun n => by
      change t.values n + (1 + -t.values n) = 1
      grind only)
    exact p.cancel ho (ue ▸ hu) add ▸ tw

theorem Three.separates (x y q : X) (hq : Quadrance Q e f true x y q) :
    Origin Q q ↔ x=y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨t,d,⟨u,hx,v,hy,uv⟩,k,inv,j,hj,l,hl,m,hm,ts,diff⟩ := hq
  have rays := p.full_rays r pr
  have equal : Origin Q q ↔ d=m := by
    constructor
    · intro hz
      have te := p.single ho (p.plus_zero (PencilMoves.product_axis ts) hz) diff
      have kn := (p.factors_nonzero r pr inv (p.unit_from_reflection r)).2
      exact p.right_cancel r pr h.no_box kn inv (te ▸ ts)
    · intro dm
      have te := rays.single ts (dm ▸ inv)
      have qo := p.cancel ho (te ▸ diff : Plus Q e f e q e) (p.plus_zero (.inl rfl) ho)
      exact qo.symm ▸ ho
  apply equal.trans
  obtain ⟨a,b,gx⟩ := p.grid.cover x
  obtain ⟨A,ta⟩ := h.track_axis gx.1
  obtain ⟨B,tb⟩ := h.track_axis gx.2.1
  constructor
  · intro dm
    obtain ⟨c,g,gy⟩ := p.grid.cover y
    obtain ⟨C,tc⟩ := h.track_axis gy.1
    obtain ⟨D,td⟩ := h.track_axis gy.2.1
    have tu := h.track_form gx gx ta tb ta tb hx
    have tv := h.track_form gy gy tc td tc td hy
    have tj := h.track_form gx gy ta tb tc td hj
    have den := h.track_product tu tv uv
    have num := h.track_product tj (h.track_conjugate tj hl) hm
    obtain ⟨ac,bd⟩ := gram_limit A B C D ((h.track_exact den num).mpr dm)
    obtain rfl := h.track_agree ta tc ac
    obtain rfl := h.track_agree tb td bd
    exact p.grid_unique r pr h.no_box gx gy
  · rintro rfl
    obtain rfl := p.form_unique r pr hx hj
    obtain rfl := p.form_unique r pr hx hy
    have tu := h.track_form gx gx ta tb ta tb hx
    have lu := h.track_unique (h.track_conjugate tu hl) tu
      (fun n => self_star (A.values n) (B.values n))
    exact rays.single uv (lu ▸ hm)

#print axioms gram
#print axioms gram_limit
#print axioms Three.track_product
#print axioms Three.track_conjugate
#print axioms Three.track_pairing
#print axioms Three.track_form
#print axioms Three.separates
end Concise.NativeIncidenceDiagram.LocalBook
