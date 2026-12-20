import HilbertModality.BinaryFourPoints

/-! A second parameter in the first drop when followed by another strict drop. -/
noncomputable section
namespace HilbertModality.Rows.QuarticDrop
open Module Fibers TopLayer Lex Gap.Pencil
variable {H : HF} {d : ℕ} {q : ℕ} {s t : Vec 2}

theorem separate (h : Shape H d q) (hs : s ∈ domain) (h0 : s 0 = t 0)
    (hf : ∀ i : Fin q, ∃ c : Vec q, ∀ a : W, a.card = d+1 →
      mix (d+1) q s i a = ∑ j, c j * mix (d+1) q t j a) : s 1 = t 1 := by
  let i : Fin q := ⟨q-1,by have := h.pos;omega⟩
  obtain ⟨c,hc⟩ := hf i
  let F : Vec 4 →ₗ[ℂ] ℂ :=
    (LinearMap.proj i).comp (project h.small s) -
    ∑ j, c j • (LinearMap.proj j).comp (project h.small t)
  have hu : p t = p s := by simp [p,pts,Gap.Pencil.slope,h0]
  have hz : ⊤ ≤ LinearMap.ker F := by
    rw [← (apart hs le_rfl).full (k := d+1) (by rw [Fintype.card_fin];have := h.depth;omega)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [F,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul,sub_eq_zero]
    simpa only [mix,hu,Pi.add_apply,Pi.smul_apply,smul_eq_mul,project_at] using hc a ha
  let v : Vec 4 := fun j ↦ if j.val = 3 then 1 else -extra q j.val t
  have he : project h.small t v = 0 := by
    funext j
    have hj : j.val ≠ 3 := by have := h.small;omega
    simp [project_at,v,hj]
  have hh := LinearMap.mem_ker.mp (hz (Submodule.mem_top (x := v)))
  have hi : i.val ≠ 3 := by have := h.small;omega
  have hi' : i.val+1 = q := Nat.sub_add_cancel h.pos
  simp [F,LinearMap.sum_apply,he] at hh
  simp [project_at,v,hi,extra,hi'] at hh
  linear_combination hh

def along (H : HF) (d q : ℕ) (s : Vec 2) :=
  place (base H s) (d+1) (Set.range (mix (d+1) q s))

def strict (H : HF) (d q : ℕ) (s : Vec 2) := extend H (along H d q s) (d+1) (p s)

theorem cut (h : Shape H d q) (ht : coeff H (d+2) < q) (hs : s ∈ domain) :
    Layered H (lastDegree H) (join H (along H d q s) (d+1) (p s)) := by
  change coeff H (d+1+1) < q at ht
  have hq := h.small
  have hd := h.depth
  refine join_layered h.adm (by omega) (by omega) ?_ _ ?_ ?_
  · apply (layered h hs).insert
    · rw [h.next]
      exact ⟨_,rfl,mix_full h hs⟩
    · rintro _ ⟨i,rfl⟩;exact (box_mix _ _ _).supp
    rintro _ ⟨i,rfl⟩ j
    rw [mix,map_add,map_smul,point_shift _ (by omega),point_shift _ (by omega)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem h (by omega) _))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem h (by decide) _)))
  · intro i hi
    apply Submodule.subset_span
    rw [along,place,if_pos rfl]
    exact ⟨⟨i,by omega⟩,by simp [mix,extra,show i+1 ≠ q by omega]⟩
  intro k m hk hm
  exact ⟨_,rfl,(apart hs (by omega)).full (by rw [Fintype.card_fin];omega)⟩

theorem strict_lower (h : Shape H d q) (ht : coeff H (d+2) < q) : ModalityAtLeast H 2 := by
  have hd := h.depth
  have he : d+1 ≤ lastDegree H := h.len
  have hv (s) (hs : s ∈ domain) : Valid H (strict H d q s) :=
    (cut h ht hs).valid h.adm.wellFormed
  have hh (s) (i) (hi : i ≤ d) : strict H d q s i = base H s i := by
    rw [strict,initial he (by omega),along,place,if_neg (by omega)]
  have hu (s) : strict H d q s (d+1) = Set.range (mix (d+1) q s) := by
    rw [strict,initial he le_rfl,along,place,if_pos rfl]
  apply count h hv _ hh _ (m := 1) (by decide)
  · intro s hs t hx h0 B C u A hA c _ hc
    rw [pow_one,pow_one]
    apply separate h hs h0
    intro i
    have hm : mix (d+1) q s i ∈ reads (strict H d q s) := by
      apply read (Nat.succ_pos d)
      rw [hu]
      exact ⟨i,rfl⟩
    obtain ⟨v,hv⟩ := Arrow.coefficients hA (hv _ hx) (Nat.succ_pos d)
      (hu t) hm (box_mix _ _ _).supp
    refine ⟨fun j ↦ v j * c^(d+1),fun a ha ↦ ?_⟩
    by_cases hf : fits 2 a
    · rw [hv a ha]
      apply Finset.sum_congr rfl
      intro j _
      rw [scalar_pull le_rfl hc hf (box_mix _ _ _).bound,ha,mul_assoc]
    rw [(box_mix _ _ _).bound _ hf]
    exact (Finset.sum_eq_zero fun j _ ↦ by rw [(box_mix _ _ _).bound _ hf,mul_zero]).symm
  · intro k hk hl
    rcases lt_trichotomy k (d+1) with h'|h'|h'
    · exact rows h hv hh hk (by omega)
    · subst k
      exact Listable.range (mix (d+1) q) (by rw [Fintype.card_fin,h.next]) (mix_poly _)
        (fun s _ ↦ (hu s).symm)
    exact ⟨fun s i ↦ point (p s i.val) k,fun i ↦ point_poly (pt_poly 4 i.val) k,
      fun s _ ↦ (later hl h').symm⟩
  intro s B
  exact (cut h ht s.property).letters ((hh s 1 (by omega)).trans (first h s)) B
end HilbertModality.Rows.QuarticDrop
