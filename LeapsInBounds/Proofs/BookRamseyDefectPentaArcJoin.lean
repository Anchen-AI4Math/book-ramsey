module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaArcBudget
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Arc
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}


def tag (j : V) (m : ℕ) : Prop :=
  ∃ i : Fin C.length, i.val = m ∧ bitmaskToFinset p.n (C.getD m 0) = {j}
theorem tx : tag x 7 := ⟨⟨7,by decide⟩,rfl,by decide +kernel⟩
theorem ty : tag y 8 := ⟨⟨8,by decide⟩,rfl,by decide +kernel⟩
theorem tz : tag z 12 := ⟨⟨12,by decide⟩,rfl,by decide +kernel⟩
theorem tw : tag w 3 := ⟨⟨3,by decide⟩,rfl,by decide +kernel⟩

variable (hr : RealizedQuot p A a b)
include hr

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

theorem emptyLocal (i : V) (h : i = e ∨ i = f) :
    emptyOK i (rowOf b x) (rowOf b y) (rowOf b z) (rowOf b i) = true := by
  simp only [emptyOK,Bool.and_eq_true]
  exact ⟨⟨filled hr h tx (by decide) (by decide),filled hr h ty (by decide) (by decide)⟩,
    filled hr h tz (by decide) (by decide)⟩

theorem splitE {j : V} {m : ℕ} (tj : tag j m) :
    (rowOf b j).getD 0 0 = (rowOf b e).getD m 0 + (rowOf b f).getD m 0 := by
  apply Int.ofNat_inj.mp
  rw [first hr,Int.natCast_add,atTag hr e tj,atTag hr f tj,hr.hA.symm (b e).1 (b j).1,
    hr.hA.symm (b f).1 (b j).1]

theorem emptyPair : totals (rowOf b x) (rowOf b y) (rowOf b z) (rowOf b e) (rowOf b f) = true := by
  have a1 := first hr e
  have a2 := first hr f
  rw [hr.hA.loopless,zero_add] at a1
  rw [hr.hA.loopless,add_zero,hr.hA.symm] at a2
  have h := bounds hr (i := e) (j := f) (by decide) _ a1
  rw [matchEF hr] at h
  simp only [totals,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨⟨splitE hr tx,splitE hr ty⟩,splitE hr tz⟩,Int.ofNat_inj.mp (a1.trans a2.symm)⟩,
    decide_eq_true h⟩

theorem tailOK : lastOK (rowOf b x) (rowOf b y) (rowOf b z) (rowOf b e)
    (rowOf b f) (rowOf b w) = true := by
  simp only [lastOK,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨splitE hr tw,link hr tw tx (by decide) (deficit_nonnegative hr.hA _ _)⟩,
    link hr tw ty (by decide) (deficit_nonnegative hr.hA _ _)⟩,
    link hr tw tz (by decide) (deficit_nonnegative hr.hA _ _)⟩,
    filled hr (.inl rfl) tw (by decide) (by decide)⟩,filled hr (.inr rfl) tw (by decide) (by decide)⟩

theorem accepted : anyCase = true := by
  obtain ⟨xy,xz,yz⟩ := positive hr
  have yes {u v : Bool} (h : u = true ∧ v = true) : (u && v) = true := by simpa only [Bool.and_eq_true] using h
  unfold anyCase
  refine List.any_eq_true.mpr ⟨_,domain_row hr x,?_⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr y,yes ⟨link hr tx ty (by decide) xy,?_⟩⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr z,yes
    ⟨yes ⟨link hr tx tz (by decide) xz,link hr ty tz (by decide) yz⟩,?_⟩⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr e,yes ⟨emptyLocal hr e (.inl rfl),?_⟩⟩
  refine List.any_eq_true.mpr ⟨_,domain_row hr f,yes
    ⟨yes ⟨emptyPair hr,emptyLocal hr f (.inr rfl)⟩,?_⟩⟩
  exact List.any_eq_true.mpr ⟨_,domain_row hr w,tailOK hr⟩

omit hr in
theorem exclude : ¬ Occurs A designs[16] := by
  rintro ⟨a,b,h,_⟩
  have hh := accepted h
  rw [checked] at hh
  contradiction
end Five.Arc

namespace Five
def seven : List Design :=
  [designs[0], designs[18], designs[26], designs[27], designs[29], designs[31], designs[36]]

theorem cover_110_seven (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ seven, Occurs A c := by
  obtain ⟨c,hc,occ⟩ := cover_110_eight h d edges
  have sub : c = designs[16] ∨ c ∈ seven := by
    simp only [eight,seven,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    tauto
  exact ⟨c,sub.resolve_left (by rintro rfl; exact Arc.exclude occ),occ⟩
#print axioms Arc.exclude
#print axioms cover_110_seven
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
