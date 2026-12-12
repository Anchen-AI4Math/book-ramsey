module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaForkCheck
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Fork
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}


def D (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i j : V) :=
  deficit 2 9 A (b i).1 (b j).1
theorem tight : ∀ i : Fin p.m, p.rem i.val = 0 := by decide +kernel

variable (hr : RealizedQuot p A a b)
include hr

theorem mix (i : Fin p.m) (v : V) : deficit 2 9 A (a i).1 (b v).1 = 0 := by
  have he := rem_eq_mix_sum hr i
  rw [tight, Nat.cast_zero] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => deficit_nonnegative hr.hA _ _)).mp
    he.symm v (Finset.mem_univ v)

theorem col (v : V) (i : Fin p.m) : (∑ j, p.incM j i * D b v j) = p.baseTheta v i := by
  have h := quotient_column_bounds hr v i
  simp only [mix hr,tight,mul_zero,Finset.sum_const_zero,Nat.cast_zero,add_zero,sub_zero] at h
  exact le_antisymm h.2 h.1

theorem tot (v : V) : (∑ j, D b v j) = p.rho v := by
  simpa only [D,mix hr,Finset.sum_const_zero,sub_zero] using quotient_row_budget hr v

theorem outside (v : V) (hv : v = e ∨ v = f) (j : V) (hj : j ≠ e) (hk : j ≠ f) :
    D b v j = 0 := by
  have all : ∀ l : V, l ≠ e → l ≠ f → ∃ i, p.incM l i = 1 := by decide +kernel
  obtain ⟨i,h⟩ := all j hj hk
  have z0 : p.baseTheta v i = 0 := by
    have hs : ∀ t : Fin p.m, p.baseTheta e t = 0 ∧ p.baseTheta f t = 0 := by decide +kernel
    rcases hv with rfl|rfl
    · exact (hs i).1
    · exact (hs i).2
  have le := Finset.single_le_sum (f := fun u => p.incM u i * D b v u)
      (fun u _ => mul_nonneg (by unfold QModel.incM; split <;> decide)
        (deficit_nonnegative hr.hA _ _)) (Finset.mem_univ j)
  rw [h,one_mul,col hr,z0] at le
  exact le_antisymm le (deficit_nonnegative hr.hA _ _)

theorem matchEF : D b e f = 1 := by
  have h := tot hr e
  rw [Finset.sum_eq_single f,show p.rho e = 1 by decide] at h
  · exact h
  · intro j _ hj
    by_cases he : j = e
    · subst j; exact deficit_diag hr.hA _
    exact outside hr e (.inl rfl) j he hj
  · simp

def tag (j : V) (m : ℕ) : Prop :=
  ∃ i : Fin C.length, i.val = m ∧ bitmaskToFinset p.n (C.getD m 0) = {j}
omit hr in
theorem tg9 : tag v9 9 := ⟨⟨9,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg13 : tag v13 13 := ⟨⟨13,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg14 : tag v14 14 := ⟨⟨14,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg1 : tag v1 1 := ⟨⟨1,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg7 : tag v7 7 := ⟨⟨7,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg11 : tag v11 11 := ⟨⟨11,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg3 : tag v3 3 := ⟨⟨3,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg12 : tag v12 12 := ⟨⟨12,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg5 : tag v5 5 := ⟨⟨5,by decide⟩,rfl,by decide +kernel⟩
omit hr in
theorem tg8 : tag v8 8 := ⟨⟨8,by decide⟩,rfl,by decide +kernel⟩

theorem atTag (i : V) {j : V} {m : ℕ} (t : tag j m) :
    ((rowOf b i).getD m 0 : ℤ) = A (b i).1 (b j).1 := by
  obtain ⟨l,rfl,h⟩ := t
  unfold rowOf
  rw [highCounts_eq_sum hr,h,Finset.sum_singleton]

theorem first (i : V) : ((rowOf b i).getD 0 0 : ℤ) =
    A (b i).1 (b e).1 + A (b i).1 (b f).1 := by
  have h := highCounts_eq_sum hr C i ⟨0,by decide⟩
  change ((rowOf b i).getD 0 0 : ℤ) = ∑ j ∈ bitmaskToFinset p.n 3, A (b i).1 (b j).1 at h
  rw [h,show bitmaskToFinset p.n 3 = {e,f} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_singleton]

theorem bounds {i j : V} (ne : i ≠ j) (d : ℕ) (hd : (d : ℤ) = A (b i).1 (b j).1) :
    lo i j (rowOf b i) (rowOf b j) d ≤ D b i j ∧
    D b i j ≤ hi i j (rowOf b i) (rowOf b j) d := by
  have hp := hr.partition
  rw [cells_eq] at hp
  have h := counts_deficit_interval hr hp i j ne
  unfold lo hi rowOf
  rw [hd]
  exact ⟨(le_max_right _ _).trans h.1,h.2⟩

theorem link {i j : V} {l m : ℕ} (ti : tag i l) (tj : tag j m)
    (ne : i ≠ j) {n : ℤ} (hn : n ≤ D b i j) :
    both i j l m (rowOf b i) (rowOf b j) n = true := by
  simp only [both,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨?_, hn.trans (bounds hr ne _ (atTag hr i tj)).2⟩
  exact Int.ofNat_inj.mp ((atTag hr i tj).trans ((hr.hA.symm _ _).trans (atTag hr j ti).symm))

theorem filled {i j : V} {m : ℕ} (hi : i = e ∨ i = f)
    (tj : tag j m) (he : j ≠ e) (hf : j ≠ f) :
    exactD i j (rowOf b i) (rowOf b j) ((rowOf b i).getD m 0) 0 = true := by
  have h := bounds hr (i := i) (j := j) (by rcases hi with rfl|rfl <;> exact Ne.symm (by assumption))
    _ (atTag hr i tj)
  rw [outside hr i hi j he hf] at h
  exact decide_eq_true h

theorem splitE {j : V} {m : ℕ} (tj : tag j m) :
    (rowOf b j).getD 0 0 = (rowOf b e).getD m 0 + (rowOf b f).getD m 0 := by
  apply Int.ofNat_inj.mp
  rw [first hr,Int.natCast_add,atTag hr e tj,atTag hr f tj,hr.hA.symm (b e).1 (b j).1,
    hr.hA.symm (b f).1 (b j).1]


theorem eqTag {i j : V} {l m : ℕ} (ti : tag i l) (tj : tag j m) :
    ((rowOf b i).getD m 0 == (rowOf b j).getD l 0) = true := by
  exact beq_iff_eq.mpr (Int.ofNat_inj.mp
    ((atTag hr i tj).trans ((hr.hA.symm _ _).trans (atTag hr j ti).symm)))

theorem able (i : V) {j : V} {m : ℕ} (tj : tag j m) (ne : i ≠ j) :
    decide (0 ≤ hi i j (rowOf b i) (rowOf b j) ((rowOf b i).getD m 0)) = true :=
  decide_eq_true ((show 0 ≤ D b i j from deficit_nonnegative hr.hA _ _).trans
    (bounds hr ne _ (atTag hr i tj)).2)

theorem emptyPair :
    ((rowOf b e).getD 0 0 == (rowOf b f).getD 0 0) = true ∧
    exactD e f (rowOf b e) (rowOf b f) ((rowOf b e).getD 0 0) 1 = true := by
  have a1 := first hr e
  have a2 := first hr f
  rw [hr.hA.loopless,zero_add] at a1
  rw [hr.hA.loopless,add_zero,hr.hA.symm] at a2
  have h := bounds hr (i := e) (j := f) (by decide) _ a1
  rw [matchEF hr] at h

  exact ⟨beq_iff_eq.mpr (Int.ofNat_inj.mp (a1.trans a2.symm)),decide_eq_true h⟩

theorem half : ∃ i : V, (i = u ∨ i = u') ∧
    2 * (rowOf b i).getD 13 0 ≤ (rowOf b v13).getD 4 0 := by
  have h := highCounts_eq_sum hr C v13 ⟨4,by decide⟩
  change ((rowOf b v13).getD 4 0 : ℤ) =
    ∑ j ∈ bitmaskToFinset p.n 192, A (b v13).1 (b j).1 at h
  rw [show bitmaskToFinset p.n 192 = {u,u'} by decide +kernel, Finset.sum_insert (by decide),
    Finset.sum_singleton,hr.hA.symm (b v13).1 (b u).1,hr.hA.symm (b v13).1 (b u').1,
    ← atTag hr u tg13,← atTag hr u' tg13] at h
  by_cases hu : 2 * (rowOf b u).getD 13 0 ≤ (rowOf b v13).getD 4 0
  · exact ⟨u,.inl rfl,hu⟩
  exact ⟨u',.inr rfl,by omega⟩

omit hr in
theorem yes {i j : Bool} (hi : i = true) (hj : j = true) : (i && j) = true := by
  simp [hi,hj]

theorem bit (i j : V) : ∃ d ∈ ([0,1] : List ℕ), (d : ℤ) = A (b i).1 (b j).1 := by
  rcases hr.hA.binary (b i).1 (b j).1 with h|h
  · exact ⟨0,by decide,h.symm⟩
  · exact ⟨1,by decide,h.symm⟩

theorem close : (finalRow (rowOf b e) (rowOf b f) (rowOf b v9) (rowOf b v13) (rowOf b v14) (rowOf b v1) (rowOf b v7) (rowOf b v11) (rowOf b v3) (rowOf b v12) (rowOf b v5) (rowOf b v8) u ||
    finalRow (rowOf b e) (rowOf b f) (rowOf b v9) (rowOf b v13) (rowOf b v14) (rowOf b v1) (rowOf b v7) (rowOf b v11) (rowOf b v3) (rowOf b v12) (rowOf b v5) (rowOf b v8) u') = true := by
  obtain ⟨i,hi,hh⟩ := half hr
  suffices finalRow (rowOf b e) (rowOf b f) (rowOf b v9) (rowOf b v13) (rowOf b v14) (rowOf b v1) (rowOf b v7) (rowOf b v11) (rowOf b v3) (rowOf b v12) (rowOf b v5) (rowOf b v8) i = true by
    rcases hi with rfl|rfl <;> simp [this]
  obtain ⟨d,hd,hd'⟩ := bit hr e i
  obtain ⟨g,hg,hg'⟩ := bit hr f i
  have hej : i ≠ e := by rcases hi with rfl|rfl <;> decide
  have hfj : i ≠ f := by rcases hi with rfl|rfl <;> decide
  have he := bounds hr (Ne.symm hej) d hd'
  have hf := bounds hr (Ne.symm hfj) g hg'
  rw [outside hr e (.inl rfl) i hej hfj] at he
  rw [outside hr f (.inr rfl) i hej hfj] at hf
  have hc : (rowOf b i).getD 0 0 = d + g := by
    apply Int.ofNat_inj.mp
    rw [first hr,Int.natCast_add,hd',hg',hr.hA.symm (b e).1 (b i).1,hr.hA.symm (b f).1 (b i).1]
  unfold finalRow
  refine List.any_eq_true.mpr ⟨_,domain_row hr i,yes (decide_eq_true hh) ?_⟩
  refine List.any_eq_true.mpr ⟨_,hd,?_⟩
  refine List.any_eq_true.mpr ⟨_,hg,?_⟩
  refine yes ?_ (able hr i tg8 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg5 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg12 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg3 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg11 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg7 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg1 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg14 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg13 (by rcases hi with rfl|rfl <;> decide))
  refine yes ?_ (able hr i tg9 (by rcases hi with rfl|rfl <;> decide))
  exact yes (yes (beq_iff_eq.mpr hc) (decide_eq_true he)) (decide_eq_true hf)

theorem accepted : anyCase = true := by
  unfold anyCase
  refine List.any_eq_true.mpr ⟨_,domain_row hr v9,?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v13,yes (link hr tg9 tg13 (by decide) (deficit_nonnegative hr.hA _ _)) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v14,yes (yes (link hr tg9 tg14 (by decide) (deficit_nonnegative hr.hA _ _))
    (link hr tg13 tg14 (by decide) (deficit_nonnegative hr.hA _ _))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr e,yes (yes (yes (filled hr (.inl rfl) tg9 (by decide) (by decide))
    (filled hr (.inl rfl) tg13 (by decide) (by decide)))
    (filled hr (.inl rfl) tg14 (by decide) (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr f,yes (yes (yes (yes (yes (yes (yes (yes (emptyPair hr).1
    (beq_iff_eq.mpr (splitE hr tg9)))
    (beq_iff_eq.mpr (splitE hr tg13)))
    (beq_iff_eq.mpr (splitE hr tg14)))
    (emptyPair hr).2)
    (filled hr (.inr rfl) tg9 (by decide) (by decide)))
    (filled hr (.inr rfl) tg13 (by decide) (by decide)))
    (filled hr (.inr rfl) tg14 (by decide) (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v1,yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg1))
    (eqTag hr tg1 tg9))
    (eqTag hr tg1 tg13))
    (eqTag hr tg1 tg14))
    (filled hr (.inl rfl) tg1 (by decide) (by decide)))
    (filled hr (.inr rfl) tg1 (by decide) (by decide)))
    (able hr v1 tg9 (by decide)))
    (able hr v1 tg13 (by decide)))
    (able hr v1 tg14 (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v7,yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg7))
    (eqTag hr tg7 tg9))
    (eqTag hr tg7 tg13))
    (eqTag hr tg7 tg14))
    (eqTag hr tg7 tg1))
    (filled hr (.inl rfl) tg7 (by decide) (by decide)))
    (filled hr (.inr rfl) tg7 (by decide) (by decide)))
    (able hr v7 tg9 (by decide)))
    (able hr v7 tg13 (by decide)))
    (able hr v7 tg14 (by decide)))
    (able hr v7 tg1 (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v11,yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg11))
    (eqTag hr tg11 tg9))
    (eqTag hr tg11 tg13))
    (eqTag hr tg11 tg14))
    (eqTag hr tg11 tg1))
    (eqTag hr tg11 tg7))
    (filled hr (.inl rfl) tg11 (by decide) (by decide)))
    (filled hr (.inr rfl) tg11 (by decide) (by decide)))
    (able hr v11 tg9 (by decide)))
    (able hr v11 tg13 (by decide)))
    (able hr v11 tg14 (by decide)))
    (able hr v11 tg1 (by decide)))
    (able hr v11 tg7 (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v3,yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg3))
    (eqTag hr tg3 tg9))
    (eqTag hr tg3 tg13))
    (eqTag hr tg3 tg14))
    (eqTag hr tg3 tg1))
    (eqTag hr tg3 tg7))
    (eqTag hr tg3 tg11))
    (filled hr (.inl rfl) tg3 (by decide) (by decide)))
    (filled hr (.inr rfl) tg3 (by decide) (by decide)))
    (able hr v3 tg9 (by decide)))
    (able hr v3 tg13 (by decide)))
    (able hr v3 tg14 (by decide)))
    (able hr v3 tg1 (by decide)))
    (able hr v3 tg7 (by decide)))
    (able hr v3 tg11 (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v12,yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg12))
    (eqTag hr tg12 tg9))
    (eqTag hr tg12 tg13))
    (eqTag hr tg12 tg14))
    (eqTag hr tg12 tg1))
    (eqTag hr tg12 tg7))
    (eqTag hr tg12 tg11))
    (eqTag hr tg12 tg3))
    (filled hr (.inl rfl) tg12 (by decide) (by decide)))
    (filled hr (.inr rfl) tg12 (by decide) (by decide)))
    (able hr v12 tg9 (by decide)))
    (able hr v12 tg13 (by decide)))
    (able hr v12 tg14 (by decide)))
    (able hr v12 tg1 (by decide)))
    (able hr v12 tg7 (by decide)))
    (able hr v12 tg11 (by decide)))
    (able hr v12 tg3 (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v5,yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg5))
    (eqTag hr tg5 tg9))
    (eqTag hr tg5 tg13))
    (eqTag hr tg5 tg14))
    (eqTag hr tg5 tg1))
    (eqTag hr tg5 tg7))
    (eqTag hr tg5 tg11))
    (eqTag hr tg5 tg3))
    (eqTag hr tg5 tg12))
    (filled hr (.inl rfl) tg5 (by decide) (by decide)))
    (filled hr (.inr rfl) tg5 (by decide) (by decide)))
    (able hr v5 tg9 (by decide)))
    (able hr v5 tg13 (by decide)))
    (able hr v5 tg14 (by decide)))
    (able hr v5 tg1 (by decide)))
    (able hr v5 tg7 (by decide)))
    (able hr v5 tg11 (by decide)))
    (able hr v5 tg3 (by decide)))
    (able hr v5 tg12 (by decide))) ?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr v8,yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (yes (beq_iff_eq.mpr (splitE hr tg8))
    (eqTag hr tg8 tg9))
    (eqTag hr tg8 tg13))
    (eqTag hr tg8 tg14))
    (eqTag hr tg8 tg1))
    (eqTag hr tg8 tg7))
    (eqTag hr tg8 tg11))
    (eqTag hr tg8 tg3))
    (eqTag hr tg8 tg12))
    (eqTag hr tg8 tg5))
    (filled hr (.inl rfl) tg8 (by decide) (by decide)))
    (filled hr (.inr rfl) tg8 (by decide) (by decide)))
    (able hr v8 tg9 (by decide)))
    (able hr v8 tg13 (by decide)))
    (able hr v8 tg14 (by decide)))
    (able hr v8 tg1 (by decide)))
    (able hr v8 tg7 (by decide)))
    (able hr v8 tg11 (by decide)))
    (able hr v8 tg3 (by decide)))
    (able hr v8 tg12 (by decide)))
    (able hr v8 tg5 (by decide))) ?_⟩
  exact close hr
omit hr in
theorem exclude : ¬ Occurs A designs[18] := by
  rintro ⟨a,b,h,_⟩
  have hh := accepted h
  rw [checked] at hh
  contradiction
end Five.Fork

namespace Five
def six : List Design :=
  [designs[0], designs[26], designs[27], designs[29], designs[31], designs[36]]

theorem cover_110_six (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ six, Occurs A c := by
  obtain ⟨c,hc,occ⟩ := cover_110_seven h d edges
  have sub : c = designs[18] ∨ c ∈ six := by
    simp only [seven,six,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    tauto
  exact ⟨c,sub.resolve_left (by rintro rfl; exact Fork.exclude occ),occ⟩
#print axioms Fork.exclude
#print axioms cover_110_six
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
