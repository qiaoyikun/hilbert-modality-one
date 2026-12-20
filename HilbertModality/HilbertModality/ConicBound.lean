import HilbertModality.ConicParameters
import HilbertModality.RowSplice

/-! The first drop from the conic Hilbert function, with arbitrary decreasing tail. -/
noncomputable section
namespace HilbertModality.Rows
open Module Fibers TopLayer
variable {H : HF} {d : ℕ}
open Infinitesimal

namespace Tangent
variable {R : System} {g : Row} {i : ℕ} {D : ℂ →+ ℂ}

namespace Curve
open scoped Classical
variable {A : Change} {m : ℕ} {a : Vec 2}

structure Cut (H : HF) (d m : ℕ) : Prop where
  adm : Admissible H
  high : 3 ≤ d
  present : d ≤ lastDegree H
  prefix_eq : ∀ k, 0 < k → k < d → coeff H k = 2*k+1
  bound : m ≤ 2*d
  later : ∀ k, d < k → coeff H k ≤ m
  decrease : ∀ k, d < k → k < lastDegree H → coeff H (k+1) ≤ coeff H k

def rays (d m : ℕ) (a : Vec 2) := points (ray ∘ nodes a) d m

theorem include_ray (a : Vec 2) (d : ℕ) (hi : i < m) :
    moment d (power (nodes a i)) ∈ rays d m a := by
  rw [← power_row];exact ⟨⟨i,hi⟩,rfl⟩

theorem through_rays (hg : g ∈ Submodule.span ℂ (rays d m a)) :
    ∃ c : Vec m, ∀ t, t ≤ 2*d → g (pick d t) = combo a c t := by
  rw [rays,points,Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c,rfl⟩ := hg
  refine ⟨c,fun t ht ↦ ?_⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    power_row,apply_pick _ ht,power,combo]

theorem ray_poly (i j : ℕ) : PolyOn id (fun a : Vec 2 ↦ (ray ∘ nodes a) i j) := by
  by_cases h : j < 3
  · simpa only [Function.comp_apply,ray,if_pos h] using (polynomial i).pow j
  simp only [Function.comp_apply,ray,if_neg h];exact .const _ _

theorem change_poly (m d : ℕ) (w : W) :
    PolyOn id (fun a ↦ moment d (extra m a) w) := by
  rw [show (fun a ↦ moment d (extra m a) w) = fun a ↦
      if w.card = d ∧ fits 3 w then extra m a w.sum else 0 from rfl]
  split_ifs
  · exact extra_poly _ _
  exact .const _ _

section
variable {S : Set Row}

theorem Cut.links (h : Cut H d m) (ha : a ∈ domain m) (hs : Sized d (coeff H d) S)
    (he : rays d m a ⊆ S) (hf : ∀ f ∈ S, ∃ u, f = moment d u) :
    Links H d full S (ray ∘ nodes a) := by
  have hd := h.high
  refine ⟨by omega,Curve.layered (fun k hk hu ↦ h.prefix_eq _ hk (by omega)),hs,?_,?_,?_,?_,
    h.decrease⟩
  · intro f hv;obtain ⟨u,rfl⟩ := hf f hv;exact supported _ _
  · intro f hv l
    obtain ⟨u,rfl⟩ := hf f hv
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [step _ (by omega)];exact in_full _ _
  · intro i hi
    exact Submodule.subset_span (he ⟨⟨i,hi.trans_le (h.later _ (by omega))⟩,rfl⟩)
  intro k hk _
  have := h.bound
  have := h.later k hk
  exact size (unique ha (by omega)) (by omega)

end

def list (d m : ℕ) (a : Vec 2) : Fin m ⊕ Unit → Row :=
  Sum.elim (fun j ↦ point (ray (nodes a j.val)) d) (fun _ ↦ moment d (extra m a))

def slice (d m : ℕ) (a : Vec 2) := Set.range (list d m a)

theorem slice_eq (d m : ℕ) (a : Vec 2) :
    slice d m a = insert (moment d (extra m a)) (rays d m a) := by
  ext f;constructor
  · rintro ⟨j|j,rfl⟩
    · exact .inr ⟨j,rfl⟩
    exact .inl rfl
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨.inr (),rfl⟩
  exact ⟨.inl j,rfl⟩

theorem Cut.full (h : Cut H d m) (ha : a ∈ domain m) (hm : m ≤ 3) :
    Full d (list d m a) := by
  apply full_of_coeff
  intro v he i
  let c := fun j : Fin m ↦ v (.inl j)
  have ht (t) (hi : t ≤ 2*d) : combo a c t + v (.inr ())*extra m a t = 0 := by
    simpa [Fintype.sum_sum_type,list,power_row,apply_pick _ hi,power,c,combo] using
      he _ (pick_card hi)
  have hv : v (.inr ()) = 0 := by
    apply free (a := a) hm (-c) 0
    intro t _ hu
    have hz := ht t (by have := h.high;omega)
    simp [combo,neg_mul,Finset.sum_neg_distrib] at hz ⊢
    linear_combination hz
  rcases i with j|⟨⟩
  · have := h.bound
    apply separate_powers (unique ha (by omega : m ≤ m+3)) (k := 2*d)
      (s := Finset.univ) (by simp;omega) c _ j (Finset.mem_univ _)
    intro t hu;simpa [hv] using ht t hu
  exact hv

theorem through_slice (hg : g ∈ Submodule.span ℂ (slice d m a)) :
    ∃ c : Vec m, ∃ l, ∀ t, t ≤ 2*d → g (pick d t) = combo a c t + l*extra m a t := by
  rw [slice,Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c,rfl⟩ := hg
  refine ⟨fun j ↦ c (.inl j),c (.inr ()),fun t ht ↦ ?_⟩
  simp [Finset.sum_apply,Fintype.sum_sum_type,list,power_row,apply_pick _ ht,power,combo]

theorem ray_form (f : Row) (hf : f ∈ rays d m a) : ∃ u, f = moment d u := by
  obtain ⟨i,rfl⟩ := hf
  exact ⟨_,power_row _ _⟩

theorem Cut.strict (h : Cut H d m) (he : coeff H d = m+1) (hm : m ≤ 3) :
    ModalityAtLeast H 2 := by
  let R := fun a ↦ build H d Curve.full (slice d m a) (ray ∘ nodes a)
  have hd := h.high
  have hd' := h.present
  have hc : Fintype.card (Fin m ⊕ Unit) = coeff H d := by simp [he]
  have hv : ∀ a ∈ domain m, Valid H (R a) := by
    intro a ha
    apply Links.valid _ h.adm
    apply h.links ha (show Sized d (coeff H d) (slice d m a) from sized _ hc (h.full ha hm))
    · rw [slice_eq];exact Set.subset_insert _ _
    rw [slice_eq]
    rintro f (rfl|hf)
    · exact ⟨_,rfl⟩
    exact ray_form f hf
  apply Tangent.lower (domain_set m) hv
  · apply varying hd' hv _ ray_poly
    apply Listable.range (list d m) hc _ (fun _ _ ↦ rfl)
    rintro (i|i) w
    · exact point_poly (p := fun x ↦ (ray ∘ nodes x) i.val) (ray_poly i.val) _ _
    exact change_poly _ _ _
  intro a ha D hD A hA
  have h2 : R a 2 = Curve.full 2 := below hd' (by omega : 2 < d)
  have hq : R a d = slice d m a := level hd'
  have hc := conformal (hv _ ha) hA h2
  have hi (u : Seq) (hu : moment d u ∈ slice d m a) :
      ∃ c : Vec m, ∃ l, ∀ t, t ≤ 2*d → diff A D d u t = combo a c t + l*extra m a t := by
    obtain ⟨g,hg,ht⟩ := hA.atLevel (hv _ ha) (by omega : 0 < d) (hq.symm ▸ hu)
    rw [hull,hq] at hg
    obtain ⟨c,l,hw⟩ := through_slice hg
    exact ⟨c,l,fun t h ↦ by rw [← test_rate hc _ _ h,ht _ (pick_card h),hw _ h]⟩
  apply static hd ha hD
  · intro i hi'
    obtain ⟨c,l,ht⟩ := hi _ (by rw [slice_eq];exact .inr (include_ray a d hi'))
    exact exact_speed hD hd hm ha ⟨i,hi'⟩ c l ht
  intro _
  obtain ⟨c,l,ht⟩ := hi (extra m a) (by rw [slice_eq];exact .inl rfl)
  exact ⟨c,l,fun t _ hu ↦ ht _ (by omega)⟩

def model (H : HF) (d m : ℕ) (a : Vec 2) :=
  build H d full (rays d m a) (ray ∘ nodes a)

theorem locked (hv : Valid H R) (h2 : R 2 = full 2) (hr : R d = rays d m a)
    (hd : 3 ≤ d) (hm : m ≤ 2*d) (ha : a ∈ domain m) (hD : Leibniz D)
    (h : Moves R A D) : Locked A D m a := by
  have hc := conformal hv h h2
  intro i hi
  obtain ⟨g,hg,ht⟩ := h.atLevel hv (by omega : 0 < d)
    (show moment d (power (nodes a i)) ∈ R d by rw [hr];exact include_ray _ _ hi)
  rw [hull,hr] at hg
  obtain ⟨c,he⟩ := through_rays hg
  apply fixed (unique ha (by omega)) hm hD ⟨i,hi⟩ c
  intro t hu
  rw [← test_rate hc _ _ hu,ht _ (pick_card hu)]
  exact he _ hu

theorem Cut.rayLinks (h : Cut H d m) (he : coeff H d = m) (ha : a ∈ domain m) :
    Links H d Curve.full (rays d m a) (ray ∘ nodes a) := by
  apply h.links ha _ (Set.Subset.refl _) (fun f hf ↦ ray_form f hf)
  rw [he]
  exact size (unique ha (by omega)) (Nat.le_succ_of_le h.bound)

theorem Cut.valid (h : Cut H d m) (he : coeff H d = m) :
    ∀ a ∈ domain m, Valid H (model H d m a) :=
  fun _ ha ↦ (h.rayLinks he ha).valid h.adm

theorem Cut.vary (h : Cut H d m) (he : coeff H d = m) : Vary H (domain m) (model H d m) := by
  apply varying h.present (h.valid he) _ ray_poly
  rw [he]
  exact ⟨fun a i ↦ point ((ray ∘ nodes a) i.val) d,
    fun i ↦ point_poly (p := fun a ↦ (ray ∘ nodes a) i.val) (ray_poly i.val) _,fun _ _ ↦ rfl⟩

theorem Cut.many (h : Cut H d m) (he : coeff H d = m) (hm : 5 ≤ m) :
    ModalityAtLeast H 2 := by
  apply Tangent.lower (domain_set m) (h.valid he) (h.vary he)
  intro a ha D hD A hA
  have hd := h.high
  exact static hd ha hD (locked (h.valid he a ha) (below h.present (by omega : 2 < d))
    (level h.present) hd h.bound ha hD hA) (by omega)

def anchor (H : HF) (_ : Unit) := pure 0 (lastDegree H)

def adjust (d m : ℕ) (a : Vec 2) (_ : Unit) := moment d (extra m a)

theorem Cut.bend (h : Cut H d m) (he : coeff H d = m) (ha : a ∈ domain m)
    (hl : d < lastDegree H) :
    Bend H (model H d m a) d (lastDegree H) (anchor H) (adjust d m a) := by
  have hd := h.high
  refine ⟨h.valid he _ ha,(h.rayLinks he ha).hom,by omega,hl,fun _ ↦ pure_card _ _,
    fun _ ↦ supported _ _,?_,?_⟩
  · intro i j
    rw [hull,model,below h.present (by omega : d-1 < d),adjust]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [step _ (by omega)];exact in_full _ _
  intro k hk f hf
  rw [(h.valid he _ ha).cut k (by omega) hk] at hf
  contradiction

theorem Cut.marked (h : Cut H d m) (a : Vec 2)
    (hl : d < lastDegree H) :
    point (axis 0) (lastDegree H) + moment d (extra m a) ∈
      reads (changed (model H d m a) (anchor H) (adjust d m a)) := by
  have hd := h.high
  have hx : point (axis 0) (lastDegree H) ∈ model H d m a (lastDegree H) := by
    rw [model,above le_rfl hl]
    refine ⟨⟨0,pos h.adm.wellFormed (by omega) le_rfl⟩,?_⟩
    simp [(mark a).1,ray_zero]
  apply read (by omega : 0 < lastDegree H)
  refine ⟨_,hx,?_⟩
  ext b
  simp [bend_at,anchor,adjust,point_at _ (pure_card 0 (lastDegree H)),axis,
    point,atDeg]

theorem Cut.corrected (h : Cut H d m) (he : coeff H d = m) (hl : d < lastDegree H) :
    ModalityAtLeast H 2 := by
  have hd := h.high
  apply Tangent.lower (domain_set m) (fun a ha ↦ (h.bend he ha hl).valid)
    ((h.vary he).changed (anchor H) (c := adjust d m) (fun _ ↦ change_poly _ _))
  intro a ha D hD A hA
  have hb := h.bend he ha hl
  let R := changed (model H d m a) (anchor H) (adjust d m a)
  have h2 : R 2 = Curve.full 2 :=
    (hb.same (by decide : 0 < 2) (by omega)).trans (below h.present (by omega))
  have hr : R d = rays d m a :=
    (hb.same (by omega : 0 < d) hl.ne).trans (level h.present)
  apply static hd ha hD (locked hb.valid h2 hr hd h.bound ha hD hA)
  intro _
  obtain ⟨g,hg,hg'⟩ := hA _ (h.marked a hl)
  obtain ⟨u,hu,l,hc⟩ := decompose (f := moment d (extra m a)) hb hg
  rw [hull,model,level h.present,rays,points,Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c,rfl⟩ := hu
  refine ⟨c,l,?_⟩
  intro t ht ht'
  have hm := pos h.adm.wellFormed (by omega : 0 < d) h.present
  have hw : ∃ i j k, i+j+k = d ∧ 2 ≤ j+k ∧ j+2*k = t := by
    have ht'' : 2 ≤ t := by omega
    by_cases hh : t = 2
    · exact ⟨d-2,2,0,by omega,by omega,by omega⟩
    exact ⟨d-(t-t/2),t%2,t/2,by omega,by omega,by omega⟩
  obtain ⟨i,j,k,hf,hv,rfl⟩ := hw
  have hn : (mon i j k).card = d := by rw [mon_card,hf]
  have hh := hg' (mon i j k) (by omega)
  rw [rate_add,blind_axis _ _ _ hv,zero_add,rate_eq (conformal hb.valid hA h2) _ _ hf,
    hc _ hn] at hh
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,power_row,
    eval _ hf,power,combo] using hh

theorem lower_bound (ha : Admissible H) (hd : 3 ≤ d) (hl : d ≤ lastDegree H)
    (hp : ∀ k, 0 < k → k < d → coeff H k = 2*k+1)
    (hq : coeff H d ≤ 2*d) (ht : ∀ k, d ≤ k → k < lastDegree H →
      coeff H (k+1) ≤ coeff H k) : ModalityAtLeast H 2 := by
  have hc : Cut H d (coeff H d) := by
    refine ⟨ha,hd,hl,hp,hq,?_,fun k hk ↦ ht _ hk.le⟩
    intro k hk
    by_cases he : lastDegree H < k
    · rw [beyond he];omega
    have hb : d ≤ k := hk.le
    clear hk
    induction k, hb using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ht _ hk (by omega)).trans (ih (by omega))
  by_cases hm : 5 ≤ coeff H d
  · exact hc.many rfl hm
  rcases hl.eq_or_lt with h|h
  · have hu := pos ha.wellFormed (by omega : 0 < d) hl
    apply Cut.strict (d := d) (m := coeff H d - 1) _ (by omega) (by omega)
    refine ⟨ha,hd,hl,hp,by omega,fun k hk ↦ ?_,hc.decrease⟩
    rw [beyond (by omega : lastDegree H < k)];omega
  exact hc.corrected rfl h
end Curve
end Tangent
end HilbertModality.Rows
