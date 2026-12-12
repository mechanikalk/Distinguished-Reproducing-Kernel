import NativeLocalSolution

/-! Compose two scalings of a chord from the opposite of the unit.
The directly scaled point has the same column. Its height is forced
by two incidences when the column is nonzero, and by the inverse
law in the zero column. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d o u v w t : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)

include p r

omit r in
theorem one_times (hx : Radial Q e x) : Times Q e f e x x := by
  obtain ⟨k,hk⟩ := p.make e x (.inl rfl) hx
  exact ⟨k,k,hk,hk,.inl rfl⟩

private theorem minus_unit_hit (ho : Origin Q o) (ha : Plus Q e f e a o) : Q a e := by
  have ar := ((p.vertical ho).mpr ha).axes.2.1
  have ae := p.times_one r ar
  obtain ⟨g,ge,_,_,test⟩ := r
  exact (test e a (.inl rfl) ar).mpr ⟨a,ge.symm ▸ ae,o,ho,ha⟩

include pr

theorem radial_hit (hx : Radial Q e x) (hn : ¬ Origin Q x) :
    ∃ t, Radial Q e t ∧ Q x t := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,ha⟩ := p.solve ho (.inl rfl) (zero_axis ho)
  obtain ⟨y,hy,m,_⟩ := p.divide pr hx hn ((p.vertical ho).mpr ha).axes.2.1
  obtain ⟨g,ge,_,_,test⟩ := r
  obtain ⟨t,ht⟩ := g.onto y
  have hr := (g.radial e t).mpr (by rw [ge,ht]; exact hy)
  exact ⟨t,hr,(test t x hr hx).mpr ⟨a,ht.symm ▸ m,o,ho,ha⟩⟩

/-- A nonzero column has its own axial target. The given off-axis
target and this axial one cannot share two distinct points. -/
theorem column_height (hb : ¬ Box Q) (hg : Grid Q e f u v w) (hn : ¬ Origin Q v)
    (hx : Grid Q e f a b x) (hy : Grid Q e f a c y) (ha : ¬ Origin Q a)
    (ex : Q x w) (ey : Q y w) : b=c := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨t,ht,hit⟩ := p.radial_hit r pr hx.1 ha
  have ne : w≠t := by
    rintro rfl
    exact hn ((p.point_labels r (p.on_axis ht ho) hg).2 ▸ ho)
  apply p.axis_stable r hx.2.1 hy.2.1
  intro bad
  exact hb ⟨x,y,w,t,fun h => bad (p.point_labels r (h ▸ hx) hy).2,ne,ex,ey,
    (hx.2.2.1 _ ht).mp hit,(hy.2.2.1 _ ht).mp hit⟩

/-- The two orders of evaluation are the heights obtained by scaling
the same chord once and twice. No associative scalar law is used. -/
theorem mul_assoc (hb : ¬ Box Q) (hxy : Times Q e f x y a) (hyz : Times Q e f y z b)
    (h1 : Times Q e f a z c) (h2 : Times Q e f x b d) : c=d := by
  have g := p.full_rays r pr
  have hc := product_axis h1
  have hd := product_axis h2
  have hz' := hyz
  obtain ⟨_,_,gb,gz,_⟩ := hz'
  have hz := gz.2.1
  have hy := gb.1
  have hx : Radial Q e x := by obtain ⟨_,_,k,_⟩ := hxy; exact k.1
  have ha := product_axis hxy
  apply p.axis_stable r hc hd
  intro diff
  have nz : ¬ Origin Q z := by
    intro h
    have zero {s : X} (hs : Radial Q e s) : Times Q e f s z z :=
      ⟨s,e,p.on_axis hs h,p.on_axis (.inl rfl) h,hs⟩
    have eq := g.single (zero hy) hyz
    exact diff ((g.single h1 (zero ha)).trans (g.single (zero hx) (eq.symm ▸ h2)))
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  obtain ⟨j,hj⟩ := p.solve ho er (zero_axis ho)
  have jr := ((p.vertical ho).mpr hj).axes.2.1
  have je := p.minus_unit_hit r ho hj
  have A := p.on_axis jr ho
  obtain ⟨v,hv,zv⟩ := p.radial_hit r pr hz nz
  obtain ⟨W,hW⟩ := p.make e v er hv
  obtain ⟨V,hV⟩ := p.make v e hv er
  obtain ⟨B,hB⟩ := p.make o z (zero_axis ho) hz
  have jW := p.grid.reverse _ _ jr ((hW.2.2.1 j jr).mp (p.grid.reverse _ _ er je))
  have zV := p.grid.reverse _ _ hz ((hV.2.2.1 z hz).mp (p.grid.reverse _ _ hv zv))
  have BW := p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis hz ho) hV hB hW (.inl ho) zV
  obtain ⟨s,hs⟩ := p.sum_exists ho jr ha
  have ns : ¬ Origin Q s := by
    intro h
    have eq : a=e := p.cancel ho ((p.zero_unique h ho) ▸ hs) (p.commute ho hj)
    exact diff ((g.single h1 (eq.symm ▸ p.one_times hz)).trans
      (p.undo r pr hb (eq ▸ hxy) hyz h2))
  obtain ⟨k,hk⟩ := p.sum_exists ho jr hy
  obtain ⟨M,hM⟩ := p.make k b hk.1 gb.2.1
  obtain ⟨P,hP⟩ := p.make s c hs.1 hc
  obtain ⟨D,hD⟩ := p.make s d hs.1 hd
  obtain ⟨L,hL⟩ := p.make y b hy gb.2.1
  obtain ⟨J,hJ⟩ := p.make a c ha hc
  obtain ⟨K,hK⟩ := p.make a d ha hd
  have left {q : X} (hq : Radial Q e q) := p.commute ho (p.plus_zero hq ho)
  have MW : Q M W := p.grid.lines _ _ _ _ _ _ _ (.inl jr) jW BW
    ⟨_,_,_,_,_,_,A,gz,p.commute ho hj,left hz,hB⟩
    ⟨hy,_,_,_,_,gz,p.times_one r hy,hyz,hL⟩
    ⟨_,_,_,_,_,_,A,hL,hk,left gb.2.1,hM⟩
  have DW : Q D W := p.grid.lines _ _ _ _ _ _ _ (.inl jr) jW MW
    ⟨_,_,_,_,_,_,A,hL,hk,left gb.2.1,hM⟩
    ⟨hx,_,_,_,_,hL,hxy,h2,hK⟩
    ⟨_,_,_,_,_,_,A,hK,hs,left hd,hD⟩
  have PW : Q P W := p.grid.lines _ _ _ _ _ _ _ (.inl jr) jW BW
    ⟨_,_,_,_,_,_,A,gz,p.commute ho hj,left hz,hB⟩
    ⟨ha,_,_,_,_,gz,p.times_one r ha,h1,hJ⟩
    ⟨_,_,_,_,_,_,A,hJ,hs,left hc,hP⟩
  exact diff (p.column_height r pr hb hW
    (fun g => g z (p.grid.reverse _ _ hv zv)) hP hD ns PW DW)

#print axioms one_times
#print axioms radial_hit
#print axioms column_height
#print axioms mul_assoc
end Concise.NativeIncidenceDiagram.PencilMoves
