import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Hull

open MeasureTheory Set
open scoped Pointwise
namespace MX0017.Rays

/- Work in coordinates based at the radial centre. The centre may lie
   on the boundary. No absorbency or regularity of the boundary is assumed. -/
theorem radialMin (K : Set (ℝ × ℝ)) (hc : IsCompact K)
    (x : ℝ × ℝ) (hx : x ∈ K) : ∃ y ∈ K, gauge K x • y = x := by
  let C := (Icc (0:ℝ) 1 ×ˢ K) ∩ {z : ℝ × (ℝ × ℝ) | z.1 • z.2 = x}
  have hC : IsCompact C := (isCompact_Icc.prod hc).inter_right
    (isClosed_eq (continuous_fst.smul continuous_snd) continuous_const)
  have h1 : (1,x) ∈ C := ⟨⟨⟨zero_le_one,le_rfl⟩,hx⟩,one_smul ℝ x⟩
  obtain ⟨⟨a,y⟩,⟨⟨⟨ha,ha1⟩,hy⟩,he⟩,hm⟩ :=
    hC.exists_isMinOn ⟨(1,x),h1⟩ continuous_fst.continuousOn
  change a • y = x at he
  change 0 ≤ a at ha
  change a ≤ 1 at ha1
  have hu : gauge K x ≤ a := gauge_le_of_mem ha ⟨y,hy,he⟩
  have hl : a ≤ gauge K x := by
    unfold gauge
    apply le_csInf
    · exact ⟨1,zero_lt_one, x,hx,one_smul ℝ x⟩
    rintro r ⟨hr,z,hz,hzr⟩
    rcases le_total r 1 with hr1|hr1
    · exact (isMinOn_iff.mp hm) (r,z) ⟨⟨⟨hr.le,hr1⟩,hz⟩,hzr⟩
    · exact ha1.trans hr1
  exact ⟨y,hy,by rwa [le_antisymm hu hl]⟩

theorem radialEnd (K : Set (ℝ × ℝ)) (hc : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ K) (x : ℝ × ℝ) (hx : x ∈ K) :
    (gauge K x)⁻¹ • x ∈ K ∧ gauge K x • ((gauge K x)⁻¹ • x) = x := by
  obtain ⟨y,hy,he⟩ := radialMin K hc x hx
  by_cases hn : gauge K x = 0
  · rw [hn,zero_smul] at he
    subst x
    simpa using h0
  have hm : (gauge K x)⁻¹ • x = y := by
    conv => lhs; arg 2; rw [← he]
    exact inv_smul_smul₀ hn y
  rwa [hm, and_iff_right hy]

theorem sublevel (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : ℝ × ℝ) ∈ K) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    {x ∈ K | gauge K x ≤ s} = s • K := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨y,hy,he⟩ := radialMin K hc x hx
    rcases hs.eq_or_lt with h|h
    · have hz : gauge K x = s := le_antisymm hx' (h ▸ gauge_nonneg x)
      exact ⟨y,hy,hz ▸ he⟩
    · refine ⟨(gauge K x / s) • y, hv.smul_mem_of_zero_mem h0 hy
        ⟨div_nonneg (gauge_nonneg _) hs, (div_le_iff₀ h).mpr (by simpa using hx')⟩, ?_⟩
      change s • ((gauge K x / s) • y) = x
      rw [smul_smul,mul_div_cancel₀ _ h.ne',he]
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hv.smul_mem_of_zero_mem h0 hy ⟨hs,hs1⟩, gauge_le_of_mem hs ⟨y,hy,rfl⟩⟩

theorem measurableTime (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : ℝ × ℝ) ∈ K) :
    Measurable (fun x : K => gauge K x.val) := by
  apply measurable_of_Iic
  intro s
  rcases lt_or_ge s 0 with h|h
  · have hh : (fun x : K => gauge K x.val) ⁻¹' Iic s = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hm => (not_le.mpr (lt_of_lt_of_le h (gauge_nonneg x.val))) hm
    rw [hh]
    exact MeasurableSet.empty
  rcases le_total s 1 with h1|h1
  · have hh : (fun x : K => gauge K x.val) ⁻¹' Iic s =
        (fun x : K => x.val) ⁻¹' (s • K) := by
      rw [← sublevel K hc hv h0 s h h1]
      ext x
      exact ⟨fun he => ⟨x.property,he⟩, fun he => he.2⟩
    rw [hh]
    have hsm : Continuous (fun x : ℝ × ℝ => s • x) := by fun_prop
    exact (hc.image hsm).measurableSet.preimage measurable_subtype_coe
  · have hh : (fun x : K => gauge K x.val) ⁻¹' Iic s = univ :=
      Set.eq_univ_of_forall fun x => (gauge_le_one_of_mem x.property).trans h1
    rw [hh]
    exact MeasurableSet.univ

theorem sameEnd (K : Set (ℝ × ℝ)) (s : ℝ) (hs : 0 < s) (x : ℝ × ℝ) :
    (gauge K (s • x))⁻¹ • (s • x) = (gauge K x)⁻¹ • x := by
  rw [gauge_smul_of_nonneg hs.le,smul_eq_mul,mul_inv_rev,← smul_smul,
    inv_smul_smul₀ hs.ne']

theorem jointMass (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : ℝ × ℝ) ∈ K) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (B : Set (ℝ × ℝ)) :
    volume.real {x ∈ K | gauge K x ≤ s ∧ (gauge K x)⁻¹ • x ∈ B} =
    s^2 * volume.real {x ∈ K | (gauge K x)⁻¹ • x ∈ B} := by
  have he : {x ∈ K | gauge K x ≤ s ∧ (gauge K x)⁻¹ • x ∈ B} =
      s • {x ∈ K | (gauge K x)⁻¹ • x ∈ B} := by
    ext x
    constructor
    · rintro ⟨hx,hg,hy⟩
      have hx' : x ∈ s • K := by
        rw [← sublevel K hc hv h0 s hs.le hs1]
        exact ⟨hx,hg⟩
      obtain ⟨y,hy',rfl⟩ := hx'
      rw [sameEnd K s hs] at hy
      exact ⟨y,⟨hy',hy⟩,rfl⟩
    · rintro ⟨y,⟨hy,hb⟩,rfl⟩
      refine ⟨hv.smul_mem_of_zero_mem h0 hy ⟨hs.le,hs1⟩,
        gauge_le_of_mem hs.le ⟨y,hy,rfl⟩,?_⟩
      rwa [sameEnd K s hs]
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [he,measureReal_def,Measure.addHaar_smul_of_nonneg (volume : Measure (ℝ × ℝ)) hs.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.le _), measureReal_def]
  norm_num [Module.finrank_prod]
end MX0017.Rays


open MeasureTheory Set
open scoped ENNReal
namespace MX0017.Rays

theorem productFromSections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (T : Ω → ℝ) (Y : Ω → ℝ × ℝ) (hT : Measurable T) (hY : Measurable Y)
    (h : ∀ (s : ℝ) (B : Set (ℝ × ℝ)), MeasurableSet B →
      μ {x | T x ≤ s ∧ Y x ∈ B} = ν (Iic s) * μ (Y ⁻¹' B)) :
    μ.map (fun x => (T x, Y x)) = ν.prod (μ.map Y) := by
  symm
  apply Measure.prod_eq
  intro S B hS hB
  let ρ := μ.restrict (Y ⁻¹' B)
  have he : ρ.map T = (μ (Y ⁻¹' B)) • ν := by
    apply Measure.ext_of_Iic
    intro s
    rw [Measure.map_apply hT measurableSet_Iic, smul_apply,smul_eq_mul,
        mul_comm (μ (Y ⁻¹' B)) (ν (Iic s))]
    unfold ρ
    rw [Measure.restrict_apply (hT measurableSet_Iic)]
    exact h s B hB
  have ht := congrArg (fun σ : Measure ℝ => σ S) he
  change (ρ.map T) S = ((μ (Y ⁻¹' B)) • ν) S at ht
  unfold ρ at ht
  rw [Measure.map_apply hT hS, Measure.restrict_apply (hT hS),
    smul_apply,smul_eq_mul,mul_comm] at ht
  rw [Measure.map_apply (hT.prodMk hY) (hS.prod hB), Measure.map_apply hY hB]
  exact ht

theorem sqrtMass (s : ℝ) :
    ((volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt) (Iic s) =
      if s < 0 then 0 else ENNReal.ofReal (min s 1 ^ 2) := by
  rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic,
      Measure.restrict_apply (Real.continuous_sqrt.measurable measurableSet_Iic)]
  by_cases hs : s < 0
  · rw [ite_eq_left hs]
    have h : Real.sqrt ⁻¹' Iic s = ∅ := by
      exact Set.eq_empty_of_forall_notMem (fun x he =>
        (not_le.mpr (hs.trans_le (Real.sqrt_nonneg x))) he)
    rw [h,empty_inter,measure_empty]
  · rw [ite_eq_right hs]
    have hsp : 0 ≤ s := le_of_not_gt hs
    have he : Real.sqrt ⁻¹' Iic s ∩ Icc 0 1 = Icc 0 (min s 1 ^ 2) := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Icc,Real.sqrt_le_iff]
      rcases le_total s 1 with h|h
      · rw [min_eq_left h]
        have hu : s^2 ≤ 1 := by nlinarith only [hsp,h]
        exact ⟨fun hz => ⟨hz.2.1,hz.1.2⟩,fun hz => ⟨⟨hsp,hz.2⟩,hz.1,hz.2.trans hu⟩⟩
      · rw [min_eq_right h,one_pow]
        have hl : 1 ≤ s^2 := by nlinarith only [h]
        exact ⟨fun hz => hz.2,fun hz => ⟨⟨hsp,hz.2.trans hl⟩,hz⟩⟩
    rw [he,Real.volume_Icc,sub_zero]

theorem radialProduct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → ℝ) (Y : Ω → ℝ × ℝ) (hT : Measurable T) (hY : Measurable Y)
    (ht : ∀ x, 0 ≤ T x ∧ T x ≤ 1)
    (h : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      μ.real {x | T x ≤ s ∧ Y x ∈ B} = s^2 * μ.real (Y ⁻¹' B)) :
    μ.map (fun x => (T x, Y x)) =
      ((volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt).prod (μ.map Y) := by
  apply productFromSections μ _ T Y hT hY
  intro s B hB
  rw [sqrtMass]
  by_cases hs : s < 0
  · have he : {x | T x ≤ s ∧ Y x ∈ B} = ∅ := Set.eq_empty_of_forall_notMem
      (fun x hx => not_le.mpr (hs.trans_le (ht x).1) hx.1)
    rw [ite_eq_left hs,zero_mul,he,measure_empty]
  rw [ite_eq_right hs]
  rcases le_total s 1 with h1|h1
  · rw [min_eq_left h1]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (measure_ne_top μ _))).mp ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    exact h s (le_of_not_gt hs) h1 B hB
  · have he : {x | T x ≤ s ∧ Y x ∈ B} = Y ⁻¹' B := by
      ext x
      exact ⟨fun hx => hx.2,fun hx => ⟨(ht x).2.trans h1,hx⟩⟩
    rw [min_eq_right h1,one_pow,ENNReal.ofReal_one,one_mul,he]
end MX0017.Rays

namespace MX0017.Rays

/-- Positive area on the body, expressed on its subtype. -/
theorem bodyProbability (K : Set (ℝ × ℝ)) (hc : IsCompact K)
    (hA : 0 < volume.real K) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧
      (∀ S : Set K, volume.real K * μ.real S = volume.real ((fun x : K => x.val) '' S)) ∧
      (∀ f : ℝ × ℝ → ℝ, volume.real K * (∫ x : K, f x.val ∂μ) = ∫ z in K, f z) := by
  let ν := (volume : Measure (ℝ × ℝ)).comap (fun x : K => x.val)
  have hν : ∀ S : Set K, ν S = volume ((fun x : K => x.val) '' S) :=
    comap_subtype_coe_apply hc.measurableSet volume
  have hn : volume K ≠ 0 := by
    intro h
    rw [measureReal_def,h,ENNReal.toReal_zero] at hA
    exact (lt_irrefl _) hA
  refine ⟨(volume K)⁻¹ • ν,⟨?_⟩,?_,?_⟩
  · rw [smul_apply,smul_eq_mul,hν,Set.image_univ,Subtype.range_coe]
    exact ENNReal.inv_mul_cancel hn hc.measure_lt_top.ne
  · intro S
    rw [measureReal_ennreal_smul_apply,ENNReal.toReal_inv,← mul_assoc,
        ← measureReal_def, mul_inv_cancel₀ hA.ne',one_mul,measureReal_def,hν,measureReal_def]

  · intro f
    unfold ν
    rw [integral_smul_measure, integral_subtype_comap hc.measurableSet,ENNReal.toReal_inv,
        smul_eq_mul, ← mul_assoc, ← measureReal_def,mul_inv_cancel₀ hA.ne',one_mul]

theorem radialPoint (L : Set (ℝ × ℝ)) (hc : IsCompact L) (z : ℝ × ℝ) (hz : z ∈ L)
    (hn : z ≠ 0) :
    ∀ u : ℝ, u • ((gauge L z)⁻¹ • z) ∈ L → u ≤ 1 := by
  intro u hu
  have hg : gauge L z ≠ 0 := by
    intro hg
    obtain ⟨y,_,e⟩ := radialMin L hc z hz
    rw [hg,zero_smul] at e
    exact hn e.symm
  rcases le_total u 0 with h|h
  · exact h.trans zero_le_one
  have h1 := gauge_le_one_of_mem hu
  rwa [gauge_smul_of_nonneg h, gauge_smul_of_nonneg (inv_nonneg.mpr (gauge_nonneg _)),
      smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hg,mul_one] at h1

/-- At an arbitrary centre p, including a boundary point. -/
theorem shiftedLaw (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (p : ℝ × ℝ) (hp : p ∈ K) (μ : Measure K) [IsProbabilityMeasure μ]
    (A : ℝ) (hA : 0 < A)
    (vol : ∀ S : Set K, A * μ.real S = volume.real ((fun x : K => x.val) '' S)) :
    ∃ (T : K → ℝ) (Y : K → ℝ × ℝ), Measurable T ∧ Measurable Y ∧
      (∀ x, 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧ x.val = p + T x • (Y x - p)) ∧
      (∀ᵐ x ∂μ, ∀ u : ℝ, p + u • (Y x - p) ∈ K → u ≤ 1) ∧
      μ.map (fun x => (T x,Y x)) =
        ((volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt).prod (μ.map Y) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let L := (fun z => p + z) ⁻¹' K
  have hl : IsCompact L := by
    have he : L = (fun x => x-p) '' K := by
      ext z
      constructor
      · intro hz
        exact ⟨p+z,hz,add_sub_cancel_left _ _⟩
      · rintro ⟨x,hx,rfl⟩
        change p + (x-p) ∈ K
        rwa [add_sub_cancel]
    rw [he]
    exact hc.image (continuous_id.sub continuous_const)
  have h0 : (0 : ℝ × ℝ) ∈ L := by simpa [L] using hp
  have hv' : Convex ℝ L := hv.translate_preimage_right p
  let X (x : K) : L := ⟨x.val - p,by
    change p + (x.val-p) ∈ K
    rw [add_sub_cancel]
    exact x.property⟩
  let T := fun x : K => gauge L (x.val-p)
  let Y := fun x : K => p+(T x)⁻¹ • (x.val-p)
  have hm : Measurable X := (measurable_subtype_coe.sub measurable_const).subtype_mk
  have ht : Measurable T := (measurableTime L hl hv' h0).comp hm
  have hy : Measurable Y := measurable_const.add
    (ht.inv.smul (measurable_subtype_coe.sub measurable_const))
  have hb (x : K) : 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧ x.val = p + T x • (Y x - p) := by
    obtain ⟨hm',he⟩ := radialEnd L hl h0 _ (X x).property
    refine ⟨gauge_nonneg _,gauge_le_one_of_mem (X x).property,hm',?_⟩
    unfold Y T
    change gauge L (x.val-p) • ((gauge L (x.val-p))⁻¹ • (x.val-p)) = x.val-p at he
    rw [add_sub_cancel_left,he,add_sub_cancel]
  refine ⟨T,Y,ht,hy,hb,?_,?_⟩
  · have hae : ∀ᵐ x ∂μ, x.val ≠ p := by
      rw [ae_iff,← measureReal_eq_zero_iff]
      apply mul_left_cancel₀ hA.ne'
      rw [vol,mul_zero,measureReal_def]
      have hsub : (fun x : K => x.val) '' {x : K | ¬x.val ≠ p} ⊆ {p} := by
        rintro _ ⟨x,hx,rfl⟩
        exact not_not.mp hx
      rw [measure_mono_null hsub (measure_singleton _),ENNReal.toReal_zero]
    filter_upwards [hae] with x hx
    intro u hu
    unfold Y at hu
    rw [add_sub_cancel_left] at hu
    exact radialPoint L hl _ (X x).property (sub_ne_zero.mpr hx) u hu
  apply radialProduct μ T Y ht hy (fun x => ⟨(hb x).1,(hb x).2.1⟩)
  intro s hs hs1 B _
  let C := (fun y => p+y) ⁻¹' B
  have image (P : ℝ × ℝ → Prop) :
      A * μ.real {x : K | P (x.val-p)} = volume.real {z ∈ L | P z} := by
    have he : (fun z => p+z) ⁻¹' ((fun x : K => x.val) '' {x : K | P (x.val-p)}) =
        {z ∈ L | P z} := by
      ext z
      constructor
      · rintro ⟨x,hx,he⟩
        change x.val = p+z at he
        have hvx := x.property
        change P (x.val-p) at hx
        rw [he,add_sub_cancel_left] at hx
        rw [he] at hvx
        exact ⟨hvx,hx⟩
      · rintro ⟨hz,h⟩
        exact ⟨⟨p+z,hz⟩,show P (p+z-p) by rwa [add_sub_cancel_left],rfl⟩
    rw [vol,← he,measureReal_def,measureReal_def,measure_preimage_add]
  apply mul_left_cancel₀ hA.ne'
  rw [mul_left_comm A (s^2)]
  have e₁ := image (fun z => gauge L z ≤ s ∧ (gauge L z)⁻¹ • z ∈ C)
  have e₂ := image (fun z => (gauge L z)⁻¹ • z ∈ C)
  refine e₁.trans (Eq.trans ?_ (congrArg (fun b => s^2*b) e₂.symm))
  rcases hs.eq_or_lt with hz|hp'
  · subst s
    have he : {x ∈ L | gauge L x ≤ 0 ∧ (gauge L x)⁻¹ • x ∈ C} ⊆ {(0:ℝ × ℝ)} := by
      rintro x ⟨hx,hg,_⟩
      obtain ⟨y,_,he⟩ := radialMin L hl x hx
      rw [le_antisymm hg (gauge_nonneg _),zero_smul] at he
      exact he.symm
    rw [measureReal_def,measure_mono_null he (measure_singleton _),ENNReal.toReal_zero,
        zero_pow (by decide : 2 ≠ 0),zero_mul]
  · exact jointMass L hl hv' h0 s hp' hs1 C
end MX0017.Rays


open MeasureTheory Set
namespace MX0017.Rays

/-- The substitution works even for the discontinuous tests used in the cap argument. -/
theorem sqrtMix (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ t, g t ∂((volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt)) =
      ∫ t : ℝ in 0..1, 2*t*g t := by
  have hd : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1),
      HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    intro t _
    simpa using hasDerivAt_pow 2 t
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun x : ℝ => x^2) (g := fun x => g (Real.sqrt x)) (f' := fun t => 2*t)
    ((by fun_prop : Continuous (fun x : ℝ => x^2)).continuousOn) hd
    (by intro t ht; rw [min_eq_left zero_le_one] at ht; exact mul_nonneg (by norm_num) ht.1.le)
  simp only [zero_pow (by decide : 2 ≠ 0),one_pow] at he
  rw [integral_map Real.continuous_sqrt.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← he]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Function.comp_apply,Real.sqrt_sq ht.1,mul_comm]

theorem mix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → ℝ) (Y : Ω → ℝ × ℝ) (ht : Measurable T) (hy : Measurable Y)
    (law : μ.map (fun x => (T x,Y x)) =
      ((volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt).prod (μ.map Y))
    (F : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable F)
    (hi : Integrable (fun x => F (T x,Y x)) μ) :
    (∫ x, F (T x,Y x) ∂μ) =
      ∫ x, (∫ t : ℝ in 0..1, 2*t*F (t,Y x)) ∂μ := by
  let ν := (volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt
  have hi' : Integrable F (ν.prod (μ.map Y)) := by
    rw [show ν.prod (μ.map Y) = μ.map (fun x => (T x,Y x)) from law.symm]
    exact (integrable_map_measure hf.aestronglyMeasurable
      (ht.prodMk hy).aemeasurable).mpr hi
  have gm : StronglyMeasurable (fun y => ∫ t, F (t,y) ∂ν) :=
    hf.stronglyMeasurable.integral_prod_left'
  rw [← integral_map (ht.prodMk hy).aemeasurable hf.aestronglyMeasurable,law,
      integral_prod_symm F hi',integral_map hy.aemeasurable gm.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    sqrtMix (fun t => F (t,Y x)) (hf.comp (measurable_id.prodMk measurable_const))

end MX0017.Rays


open MeasureTheory
namespace MX0017.Radial

theorem first (p y : ℝ) :
    (∫ t : ℝ in 0..1, 2*t*((1-t)*p+t*y)) = p/3+(2/3)*y := by
  have eq : (fun t : ℝ => 2*t*((1-t)*p+t*y)) =
      (fun t : ℝ => (2*p)*t + (2*(y-p))*t^2) := by funext t; ring
  rw [eq,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num
  ring

theorem second (p y : ℝ) :
    (∫ t : ℝ in 0..1, 2*t*((1-t)*p+t*y)^2) = p^2/6+(p/3)*y+(1/2)*y^2 := by
  have eq : (fun t : ℝ => 2*t*((1-t)*p+t*y)^2) =
      (fun t : ℝ => 2*p^2*t + 4*p*(y-p)*t^2 + 2*(y-p)^2*t^3) := by funext t; ring
  rw [eq,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow,integral_pow]
  norm_num
  ring

theorem quad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : Ω → ℝ) (hi : Integrable y μ) (hi2 : Integrable (fun x => y x ^ 2) μ)
    (a b c : ℝ) :
    (∫ x, a+b*y x+c*y x^2 ∂μ) = a+b*(∫ x,y x ∂μ)+c*(∫ x,y x^2 ∂μ) := by
  have hab : Integrable (fun x => a+b*y x) μ := (integrable_const a).add (hi.const_mul b)
  rw [integral_add hab (hi2.const_mul c),
    integral_add (integrable_const a) (hi.const_mul b), integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul]

theorem radialMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : Ω → ℝ) (p c : ℝ) (hi : Integrable y μ) (hi2 : Integrable (fun x => y x^2) μ)
    (h1 : (∫ x, (∫ t : ℝ in 0..1, 2*t*((1-t)*p+t*y x)) ∂μ) = 0)
    (h2 : (∫ x, (∫ t : ℝ in 0..1, 2*t*((1-t)*p+t*y x)^2) ∂μ) = c/2) :
    (∫ x,y x ∂μ) = -p/2 ∧ (∫ x,y x^2 ∂μ) = c ∧ p^2 ≤ 4*c := by
  simp_rw [first] at h1
  simp_rw [second] at h2
  rw [integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at h1
  rw [quad μ y hi hi2] at h2
  have hm : (∫ x, y x ∂μ) = -p/2 := by linarith only [h1]
  rw [hm] at h2
  have hs : (∫ x,y x^2 ∂μ) = c := by linarith only [h2]
  refine ⟨hm,hs,?_⟩
  have hv : 0 ≤ (∫ x, p^2/4 + p*y x + 1*y x^2 ∂μ) := by
    apply integral_nonneg
    intro x
    change 0 ≤ p^2/4+p*y x+1*y x^2
    linarith only [sq_nonneg (y x + p/2)]
  rw [quad μ y hi hi2,hm,hs] at hv
  linarith only [hv]

theorem deficitMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : Ω → ℝ) (δ : ℝ) (hi : Integrable y μ) (hi2 : Integrable (fun x => y x^2) μ)
    (h1 : (∫ x,y x ∂μ) = -(2-δ)/2) (h2 : (∫ x, y x^2 ∂μ) = 1) :
    (∫ x, 1+y x ∂μ) = δ/2 ∧ (∫ x, (1+y x)^2 ∂μ) = δ := by
  constructor
  · rw [integral_add (integrable_const _) hi,integral_const,probReal_univ, one_smul,h1]
    ring
  · have eq : (fun x => (1+y x)^2) = (fun x => 1+2*y x+1*y x^2) := by funext x; ring
    rw [eq,quad μ y hi hi2,h1,h2]
    ring

theorem transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → ℝ) (δ : ℝ) (hi : Integrable e μ) (hi2 : Integrable (fun x => e x^2) μ)
    (h1 : (∫ x,e x ∂μ) = δ/2) (h2 : (∫ x, e x^2 ∂μ) = δ)
    (η H : ℝ) (β γ : ℝ)
    (hβ : (∫ x, (if η < e x then 1 else 0 : ℝ) ∂μ) = β)
    (hγ : (∫ x, (if η < e x then 0 else 1-((H-η)/(H-e x))^2 : ℝ) ∂μ) = γ)
    (ib : Integrable (fun x => if η < e x then 1 else (0:ℝ)) μ)
    (ic : Integrable (fun x => if η < e x then 0 else 1-((H-η)/(H-e x))^2) μ)
    (b c k m n : ℝ)
    (test : ∀ v : ℝ, b * (if η < v then 1 else 0) +
        c * (if η < v then 0 else 1-((H-η)/(H-v))^2) ≤ k + m*v + n*v^2) :
    b*β + c*γ ≤ k + m*(δ/2) + n*δ := by
  have hx := integral_mono ((ib.const_mul b).add (ic.const_mul c))
    (((integrable_const k).add (hi.const_mul m)).add (hi2.const_mul n)) (fun x => test (e x))
  change (∫ x, b * (if η < e x then 1 else 0) +
    c * (if η < e x then 0 else 1-((H-η)/(H-e x))^2) ∂μ) ≤
    (∫ x, k + m*e x + n*e x^2 ∂μ) at hx
  rwa [integral_add (ib.const_mul b) (ic.const_mul c),integral_const_mul,
    integral_const_mul, hβ,hγ,quad μ e hi hi2, h1,h2] at hx

end MX0017.Radial

namespace MX0017.Rays

theorem compactIntegral (K : Set (ℝ × ℝ)) (hc : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (Y : K → ℝ × ℝ) (hy : Measurable Y) (hm : ∀ x, Y x ∈ K)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) : Integrable (fun x => f (Y x)) μ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const C).mono' (hf.measurable.comp hy).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => hC _ (hm x))

theorem direction (K : Set (ℝ × ℝ)) (hc : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (p : ℝ × ℝ) (T : K → ℝ) (Y : K → ℝ × ℝ)
    (ht : Measurable T) (hy : Measurable Y)
    (hb : ∀ x, 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧ x.val = p+T x • (Y x-p))
    (law : μ.map (fun x => (T x,Y x)) =
        ((volume.restrict (Icc (0:ℝ) 1)).map Real.sqrt).prod (μ.map Y))
    (u v : ℝ)
    (hc₁ : (∫ x : K, u*x.val.1+v*x.val.2 ∂μ) = 0)
    (hc₂ : (∫ x : K, (u*x.val.1+v*x.val.2)^2 ∂μ) = (u^2+v^2/3)/2) :
    (∫ x, u*(Y x).1+v*(Y x).2 ∂μ) = -(u*p.1+v*p.2)/2 ∧
    (∫ x, (u*(Y x).1+v*(Y x).2)^2 ∂μ) = u^2+v^2/3 ∧
    (u*p.1+v*p.2)^2 ≤ 4*(u^2+v^2/3) := by
  let f := fun z : ℝ × ℝ => u*z.1+v*z.2
  let F := fun z : ℝ × (ℝ × ℝ) => (1-z.1)*f p+z.1*f z.2
  have hf : Continuous f := by unfold f; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hsq : Continuous (fun z => F z ^ 2) := by fun_prop
  have eq : (fun x => F (T x,Y x)) = fun x => f x.val := by
    funext x
    change (1-T x)*f p + T x*f (Y x) = f x.val
    rw [(hb x).2.2.2]
    change (1-T x)*f p + T x*f (Y x) =
      u*(p.1+T x*((Y x).1-p.1))+v*(p.2+T x*((Y x).2-p.2))
    unfold f
    ring
  have eq₂ : (fun x => F (T x,Y x)^2) = fun x => f x.val ^ 2 :=
    congrArg (fun g : K → ℝ => fun x => g x^2) eq
  have hi : Integrable (fun x => F (T x,Y x)) μ := by
    rw [eq]
    exact compactIntegral K hc μ _ measurable_subtype_coe (fun x => x.property) f hf
  have hi₂ : Integrable (fun x => F (T x,Y x)^2) μ := by
    rw [eq₂]
    exact compactIntegral K hc μ _ measurable_subtype_coe (fun x => x.property)
      (fun z => f z^2) (by fun_prop)
  have h₁ := mix μ T Y ht hy law F hF.measurable hi
  have h₂ := mix μ T Y ht hy law (fun z => F z^2) hsq.measurable hi₂
  rw [eq] at h₁
  rw [eq₂] at h₂
  exact Radial.radialMoments μ (fun x => f (Y x)) (f p) (u^2+v^2/3)
    (compactIntegral K hc μ Y hy (fun x => (hb x).2.2.1) f hf)
    (compactIntegral K hc μ Y hy (fun x => (hb x).2.2.1) (fun z => f z^2) (by fun_prop))
    (h₁.symm.trans hc₁) (h₂.symm.trans hc₂)

theorem ellipse (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (μ : Measure K) [IsProbabilityMeasure μ] (A : ℝ) (hA : 0 < A)
    (vol : ∀ S : Set K, A * μ.real S = volume.real ((fun x : K => x.val) '' S))
    (hc₁ : ∀ u v : ℝ, (∫ x : K, u*x.val.1+v*x.val.2 ∂μ) = 0)
    (hc₂ : ∀ u v : ℝ, (∫ x : K, (u*x.val.1+v*x.val.2)^2 ∂μ) = (u^2+v^2/3)/2) :
    ∀ x y : ℝ, (x,y) ∈ K → x^2+3*y^2 ≤ 4 := by
  intro x y hp
  obtain ⟨T,Y,ht,hy,hb,_,hl⟩ := shiftedLaw K hc hv _ hp μ A hA vol
  have h := (direction K hc μ (x,y) T Y ht hy hb hl x (3*y) (hc₁ _ _) (hc₂ _ _)).2.2
  change (x*x+3*y*y)^2 ≤ 4*(x^2+(3*y)^2/3) at h
  by_contra! hn
  linarith only [h,mul_pos (show 0 < x^2+3*y^2 by linarith) (sub_pos.mpr hn)]
end MX0017.Rays

namespace MX0017.Assemble

theorem normalize (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hA : 0 < volume.real K)
    (m₁ : ∀ u v : ℝ, (∫ z in K, u*z.1 + v*z.2) = 0)
    (m₂ : ∀ u v : ℝ, (∫ z in K, (u*z.1 + v*z.2)^2) = volume.real K*((u^2+v^2/3)/2)) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧
      (∀ S : Set K, volume.real K * μ.real S = volume.real ((fun x : K => x.val) '' S)) ∧
      (∀ u v : ℝ, (∫ x : K, u*x.val.1+v*x.val.2 ∂μ) = 0) ∧
      (∀ u v : ℝ, (∫ x : K, (u*x.val.1+v*x.val.2)^2 ∂μ) = (u^2+v^2/3)/2) := by
  obtain ⟨μ,hm,hu,hint⟩ := Rays.bodyProbability K hc hA
  refine ⟨μ,hm,hu,?_,?_⟩
  · intro u v
    apply mul_left_cancel₀ hA.ne'
    rw [mul_zero]
    exact (hint (fun z => u*z.1+v*z.2)).trans (m₁ u v)
  · intro u v
    apply mul_left_cancel₀ hA.ne'
    exact (hint (fun z => (u*z.1+v*z.2)^2)).trans (m₂ u v)
end MX0017.Assemble


namespace MX0017.Inner

/- H is the distance from p to x = -1.  A ray ending at x = -1 + e
   crosses the section at x = -1 + η precisely when e ≤ η. -/
theorem capRay (H η e : ℝ) (hη : 0 ≤ η) (hlt : η < H) :
    H * (if η < e then 0 else 1 - ((H - η) / (H - e))^2) ≤
      2 * η + |e| - e := by
  have hH : 0 < H := hη.trans_lt hlt
  split
  next => linarith [le_abs_self e]
  next hs =>
    have hd : 0 < H - e := by linarith
    have hf : (H - η) / (H - e) + (η - e) / (H - e) = 1 := by
      rw [← add_div, show H - η + (η - e) = H - e by ring, div_self hd.ne']
    have hq : 1 - ((H - η) / (H - e))^2 ≤ 2 * ((η - e) / (H - e)) := by
      nlinarith only [hf, sq_nonneg (1 - (H - η) / (H - e))]
    apply le_trans (mul_le_mul_of_nonneg_left hq hH.le)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd]
    rcases le_total 0 e with he | he
    · rw [abs_of_nonneg he]
      nlinarith only [mul_nonneg he (sub_nonneg.mpr hlt.le)]
    · rw [abs_of_nonpos he]
      nlinarith only [mul_nonneg (neg_nonneg.mpr he) (sub_nonneg.mpr (le_of_not_gt hs))]

/- The transfer hypothesis is positivity of integration on five explicit
   functions of e.  It uses E[e] = δ/2 and E[e²] = δ. -/
theorem rayEstimates (H η δ d β γ : ℝ)
    (hη : 0 ≤ η) (hlt : η < H) (hd : 0 ≤ d) (hd2 : d^2 = δ)
    (transfer : ∀ b c k m n : ℝ,
      (∀ e : ℝ, b * (if η < e then 1 else 0) +
        c * (if η < e then 0 else 1 - ((H - η) / (H - e))^2) ≤
        k + m * e + n * e^2) →
      b * β + c * γ ≤ k + m * (δ / 2) + n * δ) :
    η^2 * β ≤ δ ∧ H * γ ≤ 2 * η + d := by
  constructor
  · have h := transfer (η^2) 0 0 0 1 (by
      intro e
      by_cases he : η < e
      · rw [ite_eq_left he]
        nlinarith only [he, hη]
      · rw [ite_eq_right he]
        nlinarith only [sq_nonneg e])
    linarith only [h]
  · have hδ : 0 ≤ δ := by rw [← hd2]; exact sq_nonneg d
    have major (t : ℝ) (ht : 0 ≤ t) :
        2 * t * (H * γ) ≤ 4 * t * η + t^2 + δ := by
      have h := transfer 0 (2*t*H) (4*t*η + t^2) (-2*t) 1 (by
        intro e
        have hh := mul_le_mul_of_nonneg_left (capRay H η e hη hlt)
          (show 0 ≤ 2*t by linarith)
        have hs := sq_nonneg (t - |e|)
        rw [sub_sq, sq_abs] at hs
        linarith only [hh, hs])
      linarith only [h, mul_nonneg ht hδ]
    rcases hd.eq_or_lt with hz | hp
    · by_contra! hb
      have ht : 0 < H * γ - 2 * η := by linarith
      have hδ0 : δ = 0 := by rw [← hd2, ← hz]; norm_num
      have hm := major (H * γ - 2 * η) ht.le
      nlinarith only [hm, hδ0, sq_pos_of_pos ht]
    · have hm := major d hd
      apply le_of_mul_le_mul_left _ hp
      linarith only [hm, hd2]

/- A right-continuous survival probability at the zero section suffices
   to handle zero second moment without division by a zero threshold. -/
theorem tailZero (β : ℝ → ℝ)
    (hr : ∀ c : ℝ, (∀ t : ℝ, 0 < t → t < 1 → β t ≤ c) → β 0 ≤ c)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → t^2 * β t ≤ 0) :
    β 0 ≤ 0 := by
  apply hr
  intro t ht ht1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  simpa using hm t ht ht1

/- Segment interpolation in the two coordinates of the paper. -/
theorem interpolate (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (x y X Y t : ℝ) (hp : (x,y) ∈ K) (hq : (X,Y) ∈ K)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1-t)*x+t*X, (1-t)*y+t*Y) ∈ K := by
  have h := hK hp hq (sub_nonneg.mpr ht1) ht (show 1-t+t = 1 by ring)
  exact h

theorem chordInterval (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (x l u y : ℝ) (hl : (x,l) ∈ K) (hu : (x,u) ∈ K)
    (hly : l ≤ y) (hyu : y ≤ u) : (x,y) ∈ K := by
  rcases (hly.trans hyu).eq_or_lt with h | h
  · have hy : y = l := by linarith
    rwa [hy]
  have hp := sub_pos.mpr h
  let t := (y-l)/(u-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hly) hp.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hmul : t * (u-l) = y-l := div_mul_cancel₀ _ hp.ne'
  have hi := interpolate K hK x l x u t hl hu ht ht1
  rw [show (1-t)*x+t*x = x by ring, show (1-t)*l+t*u = y by linarith only [hmul]] at hi
  exact hi


/- Interpolating from the apex to both ends of a symmetric subinterval,
   then between the resulting points, handles t = 0 and t = 1 as well. -/
theorem coneSection (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (h a x₀ b t x y : ℝ)
    (hp : (h,a) ∈ K) (hl : (x₀,-b) ∈ K) (hu : (x₀,b) ∈ K)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : (1-t)*h+t*x₀ = x)
    (hy : |y| + (1-t)*|a| ≤ t*b) :
    (x,y) ∈ K := by
  have h₁ := interpolate K hK h a x₀ (-b) t hp hl ht ht1
  have h₂ := interpolate K hK h a x₀ b t hp hu ht ht1
  rw [hx] at h₁ h₂
  apply chordInterval K hK x _ _ y h₁ h₂
  · linarith only [hy, neg_le_abs y,
      mul_le_mul_of_nonneg_left (le_abs_self a) (sub_nonneg.mpr ht1)]
  · linarith only [hy, le_abs_self y,
      mul_le_mul_of_nonneg_left (neg_le_abs a) (sub_nonneg.mpr ht1)]

/- Coordinate description of a nonnegative homothetic triangle. -/
theorem triangleOfVertices (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (r : ℝ) (hr : 0 < r)
    (hp : (2*r, (0:ℝ)) ∈ K) (hl : (-r,-r) ∈ K) (hu : (-r,r) ∈ K) :
    ∀ x y : ℝ, -r ≤ x → x + 3*|y| ≤ 2*r → (x,y) ∈ K := by
  intro x y hx hy
  let t := (2*r-x)/(3*r)
  have hD : 0 < 3*r := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith [abs_nonneg y]) hD.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hD).mpr (by linarith)
  have heq : t * (3*r) = 2*r-x := div_mul_cancel₀ _ hD.ne'
  apply coneSection K hK (2*r) 0 (-r) r t x y hp hl hu ht ht1
  · linarith only [heq]
  · rw [abs_zero]
    linarith only [heq, hy]

theorem scales (s d δ : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hs3 : s^3 = δ) (hd2 : d^2 = δ) (hsmall : δ ≤ 1/1000) :
    0 ≤ δ ∧ s ≤ 1/10 ∧ d ≤ 1/30 ∧ d ≤ 8*s/25 := by
  have hδ : 0 ≤ δ := by rw [← hd2]; exact sq_nonneg d
  have hs1 : s ≤ 1/10 := by
    by_contra! h
    have h2 : (1:ℝ)/100 < s^2 := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_right h2 (show 0 < s by linarith), hs3, hsmall, h]
  have hd1 : d ≤ 1/30 := by nlinarith
  refine ⟨hδ, hs1, hd1, ?_⟩
  have hds := mul_le_mul_of_nonneg_right hs1 (sq_nonneg s)
  by_contra! h
  nlinarith only [hds, hd2, hs3, sq_nonneg s, hs, h]

theorem apexBound (s d δ a : ℝ) (hd : 0 ≤ d) (hds : d ≤ 8*s/25)
    (hd2 : d^2 = δ) (ha : (2-δ)^2+3*a^2 ≤ 4) :
    |a| ≤ 2*s/5 := by
  have h1 : |a| ≤ 6*d/5 := by
    by_contra! h
    have haux := mul_pos (sub_pos.mpr h) (show 0 < |a|+6*d/5 by linarith)
    have hid : (|a|-6*d/5) * (|a|+6*d/5) = a^2-(6*d/5)^2 := by
      rw [← sq_abs a]; ring
    rw [hid] at haux
    nlinarith only [haux, ha, hd2, sq_nonneg δ, sq_nonneg d]
  linarith

/- The inner section has half-width at least 1 - 10s/9. -/
theorem innerWidth (s d δ A β γ w : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1/10) (hds : d ≤ 8*s/25)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/1000)
    (hA : 3 ≤ A)
    (hb : β ≤ 4*s/9)
    (hc : (3-δ)*γ ≤ 2*(3*s/2) + d)
    (hm : (1-β-γ)*A ≤ (3-δ-3*s/2)*w) :
    1-10*s/9 ≤ w := by
  have hg : γ ≤ 10*s/9 := by
    apply le_of_mul_le_mul_left _ (show 0 < 3-δ by linarith)
    linarith only [hc, hds, mul_le_mul_of_nonneg_right hsmall hs, hs]
  have ht : 0 ≤ 1-β-γ := by linarith
  have ha := mul_le_mul_of_nonneg_left hA ht
  apply le_of_mul_le_mul_left _ (show 0 < 3-δ-3*s/2 by linarith)
  have hr : 0 ≤ 1-10*s/9 := by linarith
  linarith only [ha, hm, hb, hg, mul_nonneg hδ hr, mul_le_mul_of_nonneg_right hs1 hs]

theorem sectionEllipse (s y : ℝ) (hs : 0 ≤ s)
    (hell : (-1+3*s/2)^2+3*y^2 ≤ 4) : |y| ≤ 1+s/2 := by
  by_contra! hb
  have h2 := mul_pos (sub_pos.mpr hb) (show 0 < |y|+(1+s/2) by linarith)
  have heq : (|y| - (1+s/2))*(|y|+(1+s/2)) = y^2-(1+s/2)^2 := by
    rw [← sq_abs y]; ring
  rw [heq] at h2
  nlinarith only [hell, h2, sq_nonneg s]

theorem symmetricBase (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (s w : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1/10) (hw : 1-10*s/9 ≤ w)
    (hell : ∀ x y : ℝ, (x,y) ∈ K → x^2+3*y^2 ≤ 4)
    (hend : 0 < w → ∃ l u : ℝ, u-l = 2*w ∧
      (-1+3*s/2,l) ∈ K ∧ (-1+3*s/2,u) ∈ K) :
    (-1+3*s/2,-(1-11*s/4)) ∈ K ∧ (-1+3*s/2,1-11*s/4) ∈ K := by
  obtain ⟨l, u, hlen, hl, hu⟩ := hend (by linarith)
  have hu' := sectionEllipse s u hs (hell _ _ hu)
  have hl' := sectionEllipse s l hs (hell _ _ hl)
  have h₁ : l ≤ -(1-11*s/4) := by linarith [le_abs_self u]
  have h₂ : 1-11*s/4 ≤ u := by linarith [neg_le_abs l]
  constructor <;> apply chordInterval K hK _ _ _ _ hl hu <;> linarith


theorem innerVertices (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (s δ a : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1/10)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/1000) (hs3 : s^3 = δ)
    (hp : (2-δ,a) ∈ K) (ha : |a| ≤ 2*s/5)
    (hl : (-1+3*s/2,-(1-11*s/4)) ∈ K) (hu : (-1+3*s/2,1-11*s/4) ∈ K) :
    (2*(1-4*s), (0:ℝ)) ∈ K ∧ (-(1-4*s),-(1-4*s)) ∈ K ∧
      (-(1-4*s),1-4*s) ∈ K := by
  let D := 3-δ-3*s/2
  have hD0 : 5/2 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := by linarith
  have hD3 : D ≤ 3 := by dsimp [D]; linarith
  have hδs : δ ≤ s := by
    have hs2 : s^2 ≤ s := by nlinarith only [hs, hs1]
    nlinarith only [mul_le_mul_of_nonneg_right hs2 hs, hs2, hs3]
  constructor
  · let t := (8*s-δ)/D
    have ht : 2*s ≤ t := (le_div_iff₀ hD).mpr (by
      linarith only [hδs, hs, mul_le_mul_of_nonneg_left hD3 hs])
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := (div_le_iff₀ hD).mpr (by linarith)
    have heq : t * (3-δ-3*s/2) = 8*s-δ := div_mul_cancel₀ _ hD.ne'
    apply coneSection K hK _ _ _ _ t _ _ hp hl hu ht0 ht1
    · linarith only [heq]
    · rw [abs_zero]
      have hb : 1/2 ≤ 1-11*s/4 := by linarith
      linarith only [ht, hs, ha, mul_nonneg ht0 (abs_nonneg a),
        mul_le_mul_of_nonneg_left hb ht0]
  · let p := (5*s/2)/D
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hD.le
    have hps : p ≤ s := (div_le_iff₀ hD).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hD0 hs])
    have hpeq : p * (3-δ-3*s/2) = 5*s/2 := div_mul_cancel₀ _ hD.ne'
    have ht : 0 ≤ 1-p := by linarith
    have ht1 : 1-p ≤ 1 := by linarith
    have hx : (1-(1-p))*(2-δ)+(1-p)*(-1+3*s/2) = -(1-4*s) := by
      linarith only [hpeq]
    have hba : 1-11*s/4+|a| ≤ 1 := by linarith
    have hy : |1-4*s|+(1-(1-p))*|a| ≤ (1-p)*(1-11*s/4) := by
      rw [abs_of_nonneg (show 0 ≤ 1-4*s by linarith)]
      linarith only [mul_le_mul_of_nonneg_left hba hp0, hps, hs]
    constructor
    · apply coneSection K hK _ _ _ _ (1-p) _ _ hp hl hu ht ht1 hx
      rw [abs_neg]
      exact hy
    · exact coneSection K hK _ _ _ _ (1-p) _ _ hp hl hu ht ht1 hx hy

/- Outer base.  The cap contains the triangle on the chord and (x,y)
   for x to the left.  Cross multiplication avoids division by area. -/
theorem outerBase (K : Set (ℝ × ℝ))
    (δ d A β γ w : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/1000)
    (hd : 0 ≤ d) (hd1 : d ≤ 1/30) (hA : 3 ≤ A)
    (hb : β ≤ 1/4)
    (hc : (3-δ)*γ ≤ 2*(2*d) + d)
    (hm : (1-β-γ)*A ≤ (3-δ-2*d)*w)
    (hcap : ∀ x y : ℝ, (x,y) ∈ K → x < -1+2*d → (-1+2*d-x)*w ≤ γ*A) :
    ∀ x y : ℝ, (x,y) ∈ K → -1-6*d ≤ x := by
  have hA0 : 0 < A := by linarith
  have hg : γ ≤ 167/100*d := by
    apply le_of_mul_le_mul_left _ (show 0 < 3-δ by linarith)
    linarith only [hc, hd, mul_le_mul_of_nonneg_right hsmall hd]
  have hfrac : 69/100 ≤ 1-β-γ := by linarith
  have hmass := (mul_le_mul_of_nonneg_right hfrac hA0.le).trans hm
  have hw : 0 < w := by
    by_contra! hw0
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 3-δ-2*d by linarith) hw0
    linarith only [hA0, hn, hmass]
  have hwidth : 69/100*A ≤ 3*w := by
    have h := mul_le_mul_of_nonneg_right (show 3-δ-2*d ≤ 3 by linarith) hw.le
    exact hmass.trans h
  intro x y hk
  rcases lt_or_ge x (-1+2*d) with hx | hx
  · apply le_of_mul_le_mul_right _ hw
    linarith only [hcap x y hk hx, mul_le_mul_of_nonneg_right hg hA0.le,
      mul_le_mul_of_nonneg_left hwidth hd, mul_nonneg hd hA0.le]
  · linarith

/- Passing from squared thresholds to the two concrete exceptional masses.
   At s = d = 0 the one-sided limit replaces cancellation. -/
theorem thresholdBounds (s d δ : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hs3 : s^3 = δ) (hd2 : d^2 = δ) (hs1 : s ≤ 1/10) (hd1 : d ≤ 1/30)
    (β : ℝ → ℝ)
    (hr : ∀ c : ℝ, (∀ t : ℝ, 0 < t → t < 1 → β t ≤ c) → β 0 ≤ c)
    (hm : ∀ t : ℝ, 0 ≤ t → t < 1 → t^2 * β t ≤ δ) :
    β (3*s/2) ≤ 4*s/9 ∧ β (2*d) ≤ 1/4 := by
  have hz (h : δ = 0) : β 0 ≤ 0 := by
    apply tailZero β hr
    intro t ht ht1
    exact (hm t ht.le ht1).trans h.le
  constructor
  · rcases hs.eq_or_lt with h | h
    · rw [← h] at hs3 ⊢
      have h0 := hz (by linarith)
      simpa using h0
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 3*s/2 by linarith))
      linarith only [hs3, hm (3*s/2) (by linarith) (by linarith)]
  · rcases hd.eq_or_lt with h | h
    · rw [← h] at hd2 ⊢
      have h0 := hz (by linarith)
      rw [mul_zero]
      linarith
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 2*d by linarith))
      linarith only [hd2, hm (2*d) (by linarith) (by linarith)]

/- The statements about areas are local to vertical chords.  A zero-width
   chord does not need endpoints, so an empty section can also be encoded. -/
theorem movingSection (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (s d δ A a : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hs3 : s^3 = δ) (hd2 : d^2 = δ)
    (hsmall : δ ≤ 1/1000) (hA : 3 ≤ A)
    (hp : (2-δ,a) ∈ K)
    (hell : ∀ x y : ℝ, (x,y) ∈ K → x^2+3*y^2 ≤ 4)
    (β γ w : ℝ → ℝ)
    (hr : ∀ c : ℝ, (∀ t : ℝ, 0 < t → t < 1 → β t ≤ c) → β 0 ≤ c)
    (transfer : ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ b c k m n : ℝ,
      (∀ e : ℝ, b * (if η < e then 1 else 0) +
        c * (if η < e then 0 else 1 - ((3-δ-η) / (3-δ-e))^2) ≤
        k + m * e + n * e^2) →
      b * β η + c * γ η ≤ k + m * (δ / 2) + n * δ)
    (area : ∀ η : ℝ, 0 ≤ η → η < 1 →
      (0 < w η → ∃ l u : ℝ, u-l = 2*w η ∧ (-1+η,l) ∈ K ∧ (-1+η,u) ∈ K) ∧
      (1-β η-γ η)*A ≤ (3-δ-η)*w η ∧
      (∀ x y : ℝ, (x,y) ∈ K → x < -1+η → (-1+η-x)*w η ≤ γ η*A)) :
    (∀ x y : ℝ, -(1-4*s) ≤ x → x + 3*|y| ≤ 2*(1-4*s) → (x,y) ∈ K) ∧
    (∀ x y : ℝ, (x,y) ∈ K → -1-6*d ≤ x) := by
  obtain ⟨hδ, hs1, hd1, hds⟩ := scales s d δ hs hd hs3 hd2 hsmall
  have hray (η : ℝ) (hη : 0 ≤ η) (hη1 : η < 1) :=
    rayEstimates (3-δ) η δ d (β η) (γ η) hη (by linarith)
      hd hd2 (transfer η hη hη1)
  obtain ⟨hbi, hbo⟩ := thresholdBounds s d δ hs hd hs3 hd2 hs1 hd1 β hr
    (fun t ht ht1 => (hray t ht ht1).1)
  constructor
  · have ht : 0 ≤ 3*s/2 := by linarith
    have ht1 : 3*s/2 < 1 := by linarith
    obtain ⟨hend, hm, _⟩ := area (3*s/2) ht ht1
    have hw := innerWidth s d δ A _ _ _ hs hs1 hds hδ hsmall hA hbi
      (hray (3*s/2) ht ht1).2 hm
    obtain ⟨hl, hu⟩ := symmetricBase K hK s _ hs hs1 hw hell hend
    have ha := apexBound s d δ a hd hds hd2 (hell _ _ hp)
    obtain ⟨hp',hl',hu'⟩ := innerVertices K hK s δ a hs hs1 hδ hsmall hs3 hp ha hl hu
    exact triangleOfVertices K hK (1-4*s) (by linarith) hp' hl' hu'
  · have ht : 0 ≤ 2*d := by linarith
    have ht1 : 2*d < 1 := by linarith
    obtain ⟨_, hm, hc⟩ := area (2*d) ht ht1
    exact outerBase K δ d A _ _ _ hδ hsmall hd hd1 hA hbo (hray (2*d) ht ht1).2 hm hc

/- Specialized zero branch.  No division by δ, s or d is used. -/
theorem zeroDeficit (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (A a : ℝ) (hA : 3 ≤ A)
    (hp : (2,a) ∈ K)
    (hell : ∀ x y : ℝ, (x,y) ∈ K → x^2+3*y^2 ≤ 4)
    (β γ w : ℝ → ℝ)
    (hr : ∀ c : ℝ, (∀ t : ℝ, 0 < t → t < 1 → β t ≤ c) → β 0 ≤ c)
    (transfer : ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ b c k m n : ℝ,
      (∀ e : ℝ, b * (if η < e then 1 else 0) +
        c * (if η < e then 0 else 1 - ((3-η) / (3-e))^2) ≤
        k + m * e + n * e^2) → b * β η + c * γ η ≤ k)
    (area : ∀ η : ℝ, 0 ≤ η → η < 1 →
      (0 < w η → ∃ l u : ℝ, u-l = 2*w η ∧ (-1+η,l) ∈ K ∧ (-1+η,u) ∈ K) ∧
      (1-β η-γ η)*A ≤ (3-η)*w η ∧
      (∀ x y : ℝ, (x,y) ∈ K → x < -1+η → (-1+η-x)*w η ≤ γ η*A)) :
    a = 0 ∧
    (∀ x y : ℝ, -1 ≤ x → x + 3*|y| ≤ 2 → (x,y) ∈ K) ∧
    (∀ x y : ℝ, (x,y) ∈ K → -1 ≤ x) := by
  constructor
  · have h : a^2 = 0 := by nlinarith only [hell 2 a hp, sq_nonneg a]
    exact sq_eq_zero_iff.mp h
  · have h := movingSection K hK 0 0 0 A a le_rfl le_rfl (by norm_num)
      (by norm_num) (by norm_num) hA (by simpa using hp) hell β γ w hr
      (by simpa using transfer) (by simpa using area)
    simpa using h


/- Geometry behind the area transfer.  On a long ray, a point strictly
   before x₀ factors through a point of the chord even when X = x₀. -/
theorem rayToChord (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (h a x₀ l u X Y t : ℝ) (hp : (h,a) ∈ K) (hX : (X,Y) ∈ K)
    (hx : X ≤ x₀) (hx₀ : x₀ < h) (ht : 0 ≤ t)
    (hbefore : x₀ < (1-t)*h+t*X)
    (hchord : ∀ q : ℝ, (x₀,q) ∈ K → l ≤ q ∧ q ≤ u) :
    ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
      ((1-t)*h+t*X, (1-t)*a+t*Y) = ((1-r)*h+r*x₀, (1-r)*a+r*q) := by
  have hd : 0 < h-X := by linarith
  let v := (h-x₀)/(h-X)
  have hv : 0 < v := div_pos (sub_pos.mpr hx₀) hd
  have hv1 : v ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hvx : v*(h-X) = h-x₀ := div_mul_cancel₀ _ hd.ne'
  have hq := interpolate K hK h a X Y v hp hX hv.le hv1
  have hxo : (1-v)*h+v*X = x₀ := by linarith only [hvx]
  rw [hxo] at hq
  obtain ⟨hl,hu⟩ := hchord _ hq
  let r := t/v
  have hr : 0 ≤ r := div_nonneg ht hv.le
  have hr1 : r ≤ 1 := (div_le_iff₀ hv).mpr (by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hbefore, hvx])
  have hrx : r*v = t := div_mul_cancel₀ _ hv.ne'
  refine ⟨r, (1-v)*a+v*Y, hr, hr1, hl, hu, ?_⟩
  rw [← hxo, ← hrx]
  apply Prod.ext
  · change (1-r*v)*h+r*v*X = (1-r)*h+r*((1-v)*h+v*X)
    ring
  · change (1-r*v)*a+r*v*Y = (1-r)*a+r*((1-v)*a+v*Y)
    ring

/- μ may be the outer area restricted to K.  The geometric inputs
   consist of a vertical triangle area formula, a chord, the two
   radial masses and elementary outer-measure properties. -/
theorem sectionAreas (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (h a x₀ l u w A β γ : ℝ) (hp : (h,a) ∈ K) (hx₀ : x₀ < h)
    (hlu : l ≤ u) (hlen : u-l = 2*w)
    (hchord : ∀ q : ℝ, (x₀,q) ∈ K → l ≤ q ∧ q ≤ u)
    (hend : 0 < w → (x₀,l) ∈ K ∧ (x₀,u) ∈ K)
    (μ : Set (ℝ × ℝ) → ℝ)
    (hpos : ∀ U, 0 ≤ μ U) (hmono : ∀ U V, U ⊆ V → μ U ≤ μ V)
    (hcover : ∀ B C D, K ⊆ B ∪ C ∪ D → A ≤ μ B + μ C + μ D)
    (htri : ∀ x y : ℝ, (x,y) ∈ K →
      μ {z | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} = |x-x₀| * ((u-l)/2))
    (hcap : μ {z | z ∈ K ∧ z.1 ≤ x₀} = γ*A)
    (hshort : ∃ B, μ B ≤ β*A ∧
      ∀ z ∈ K, z ∉ B → ∃ X Y t : ℝ, (X,Y) ∈ K ∧ X ≤ x₀ ∧
        0 ≤ t ∧ z = ((1-t)*h+t*X, (1-t)*a+t*Y)) :
    (0 < w → ∃ i j : ℝ, j-i = 2*w ∧ (x₀,i) ∈ K ∧ (x₀,j) ∈ K) ∧
    (1-β-γ)*A ≤ (h-x₀)*w ∧
    (∀ x y : ℝ, (x,y) ∈ K → x < x₀ → (x₀-x)*w ≤ γ*A) := by
  let C := {z : ℝ × ℝ | z ∈ K ∧ z.1 ≤ x₀}
  let S (x y : ℝ) := {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
    l ≤ q ∧ q ≤ u ∧ z = ((1-r)*x+r*x₀, (1-r)*y+r*q)}
  have hC : μ C = γ*A := hcap
  have hS (x y : ℝ) (hk : (x,y) ∈ K) : μ (S x y) = |x-x₀| * w := by
    change μ {z | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} = _
    rw [htri x y hk, show (u-l)/2 = w by linarith]
  refine ⟨fun hw => ⟨l, u, hlen, hend hw⟩, ?_, ?_⟩
  · obtain ⟨B, hB, hlong⟩ := hshort
    have hcov : K ⊆ B ∪ C ∪ S h a := by
      intro z hz
      by_cases hb : z ∈ B
      · exact Or.inl (Or.inl hb)
      by_cases hc : z.1 ≤ x₀
      · exact Or.inl (Or.inr ⟨hz, hc⟩)
      obtain ⟨X,Y,t,hX,hx,ht,hz'⟩ := hlong z hz hb
      rw [hz'] at hc ⊢
      exact Or.inr (rayToChord K hK h a x₀ l u X Y t hp hX hx hx₀ ht
        (lt_of_not_ge hc) hchord)
    have hA := hcover B C (S h a) hcov
    rw [hC, hS h a hp, abs_of_pos (sub_pos.mpr hx₀)] at hA
    linarith only [hA, hB]
  · intro x y hk hx
    by_cases hw : 0 < w
    · obtain ⟨hl,hu⟩ := hend hw
      have hsub : S x y ⊆ C := by
        rintro z ⟨r,q,hr,hr1,hlq,hqu,rfl⟩
        have hq := chordInterval K hK x₀ l u q hl hu hlq hqu
        refine ⟨interpolate K hK x y x₀ q r hk hq hr hr1, ?_⟩
        change (1-r)*x + r*x₀ ≤ x₀
        linarith only [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr hr1)]
      have hm := hmono _ _ hsub
      rw [hC, hS x y hk, abs_of_neg (sub_neg.mpr hx)] at hm
      linarith only [hm]
    · have hw0 : w = 0 := by linarith
      rw [hw0, mul_zero, ← hC]
      exact hpos C


/- Vertical sections of a compact body have genuine extrema.  Encoding
   an empty section by zero width does not assert membership there. -/
theorem compactChord (K : Set (ℝ × ℝ)) (hc : IsCompact K) (x : ℝ) :
    ∃ w l u : ℝ, l ≤ u ∧ u-l = 2*w ∧
      (∀ q : ℝ, (x,q) ∈ K → l ≤ q ∧ q ≤ u) ∧
      (0 < w → (x,l) ∈ K ∧ (x,u) ∈ K) := by
  let C := K ∩ {z : ℝ × ℝ | z.1 = x}
  have hC : IsCompact C := hc.inter_right (isClosed_eq continuous_fst continuous_const)
  by_cases hn : C.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hC.exists_isMinOn hn continuous_snd.continuousOn
    obtain ⟨q,hq,hmax⟩ := hC.exists_isMaxOn hn continuous_snd.continuousOn
    have h₁ := isMinOn_iff.mp hmin
    have h₂ := isMaxOn_iff.mp hmax
    refine ⟨(q.2-p.2)/2, p.2, q.2, h₁ q hq, by ring, ?_, ?_⟩
    · intro y hy
      have h : (x,y) ∈ C := ⟨hy,rfl⟩
      exact ⟨h₁ _ h,h₂ _ h⟩
    · intro _
      have hpx : p.1 = x := hp.2
      have hqx : q.1 = x := hq.2
      constructor
      · rw [← hpx]
        exact hp.1
      · rw [← hqx]
        exact hq.1
  · refine ⟨0,0,0,le_rfl,by ring,?_,?_⟩
    · intro y hy
      exact False.elim (hn ⟨(x,y),hy,rfl⟩)
    · intro h
      exact False.elim ((lt_irrefl (0:ℝ)) h)

/- Combined version, with the moving-chord mass and the outer cap
   inequalities derived from the explicit area inputs above. -/
theorem movingRadial (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (s d δ A a : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hs3 : s^3 = δ) (hd2 : d^2 = δ)
    (hsmall : δ ≤ 1/1000) (hA : 3 ≤ A)
    (hp : (2-δ,a) ∈ K)
    (hell : ∀ x y : ℝ, (x,y) ∈ K → x^2+3*y^2 ≤ 4)
    (β γ : ℝ → ℝ)
    (hr : ∀ c : ℝ, (∀ t : ℝ, 0 < t → t < 1 → β t ≤ c) → β 0 ≤ c)
    (transfer : ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ b c k m n : ℝ,
      (∀ e : ℝ, b * (if η < e then 1 else 0) +
        c * (if η < e then 0 else 1 - ((3-δ-η) / (3-δ-e))^2) ≤
        k + m * e + n * e^2) →
      b * β η + c * γ η ≤ k + m * (δ / 2) + n * δ)
    (μ : Set (ℝ × ℝ) → ℝ)
    (hpos : ∀ U, 0 ≤ μ U) (hmono : ∀ U V, U ⊆ V → μ U ≤ μ V)
    (hcover : ∀ B C D, K ⊆ B ∪ C ∪ D → A ≤ μ B + μ C + μ D)
    (htri : ∀ x₀ l u : ℝ, l ≤ u → (l < u → (x₀,l) ∈ K ∧ (x₀,u) ∈ K) →
      ∀ x y : ℝ, (x,y) ∈ K →
      μ {z | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} = |x-x₀| * ((u-l)/2))
    (hcompact : IsCompact K)
    (hcap : ∀ η : ℝ, 0 ≤ η → η < 1 → μ {z | z ∈ K ∧ z.1 ≤ -1+η} = γ η*A)
    (hshort : ∀ η : ℝ, 0 ≤ η → η < 1 → ∃ B, μ B ≤ β η*A ∧
      ∀ z ∈ K, z ∉ B → ∃ X Y t : ℝ, (X,Y) ∈ K ∧ X ≤ -1+η ∧
        0 ≤ t ∧ z = ((1-t)*(2-δ)+t*X, (1-t)*a+t*Y)) :
    (∀ x y : ℝ, -(1-4*s) ≤ x → x + 3*|y| ≤ 2*(1-4*s) → (x,y) ∈ K) ∧
    (∀ x y : ℝ, (x,y) ∈ K → -1-6*d ≤ x) := by
  let w (η : ℝ) := Classical.choose (compactChord K hcompact (-1+η))
  have hchords (η : ℝ) : ∃ l u : ℝ, l ≤ u ∧ u-l = 2*w η ∧
      (∀ q : ℝ, (-1+η,q) ∈ K → l ≤ q ∧ q ≤ u) ∧
      (0 < w η → (-1+η,l) ∈ K ∧ (-1+η,u) ∈ K) :=
    Classical.choose_spec (compactChord K hcompact (-1+η))
  apply movingSection K hK s d δ A a hs hd hs3 hd2 hsmall hA hp hell β γ w hr transfer
  intro η hη hη1
  obtain ⟨l,u,hlu,hlen,hchord,hend⟩ := hchords η
  have ht := htri (-1+η) l u hlu (fun h => hend (by linarith))
  have h := sectionAreas K hK (2-δ) a (-1+η) l u (w η) A (β η) (γ η) hp
    (by linarith) hlu hlen hchord hend μ hpos hmono hcover ht (hcap η hη hη1) (hshort η hη hη1)
  rwa [show 2-δ-(-1+η) = 3-δ-η by ring] at h

end MX0017.Inner


open MeasureTheory Set
open scoped ENNReal

namespace MX0017.Cap

/- Survival at a zero threshold follows from continuity from below,
   with no assumption about an atom at zero. -/
theorem survival {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : Ω → ℝ) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → μ.real {x | t < e x} ≤ c) :
    μ.real {x | 0 < e x} ≤ c := by
  let t (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)
  have hd (n : ℕ) : 1 < (n:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have ht (n : ℕ) : 0 < t n := div_pos zero_lt_one (zero_lt_one.trans (hd n))
  have ht1 (n : ℕ) : t n < 1 := (div_lt_iff₀ (zero_lt_one.trans (hd n))).mpr (by
    linarith only [hd n])
  let F (n : ℕ) := {x | t n < e x}
  have hm : Monotone F := by
    intro i j hij x hx
    have he := one_div_le_one_div_of_le (zero_lt_one.trans (hd i))
      (add_le_add (Nat.cast_le.mpr hij) (le_refl (2:ℝ)))
    exact lt_of_le_of_lt he hx
  have heq : {x | 0 < e x} = ⋃ n, F n := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      change 0 < e x at hx
      obtain ⟨n,hn⟩ := exists_nat_gt (1/e x)
      exact ⟨n, (one_div_lt (zero_lt_one.trans (hd n)) hx).mpr (by linarith)⟩
    · rintro ⟨n,hn⟩
      exact (ht n).trans hn
  have hc : 0 ≤ c := measureReal_nonneg.trans (h _ (ht 0) (ht1 0))
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ofReal_measureReal (measure_ne_top _ _),
    heq, hm.measure_iUnion]
  apply iSup_le
  intro n
  have hb : μ.real (F n) ≤ c := h _ (ht n) (ht1 n)
  simpa only [ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hb

/- Density 2t on the ray, with apex e-coordinate H and endpoint e.
   The weak left cap includes the boundary t = r. -/
theorem onRay (H η e : ℝ) (h : η < H) :
    (∫ t : ℝ in 0..1, 2*t*(if H+t*(e-H) ≤ η then 1 else 0)) =
      if η < e then 0 else 1-((H-η)/(H-e))^2 := by
  by_cases he : η < e
  · rw [ite_eq_left he]
    have hz : (∫ t : ℝ in 0..1, 2*t*(if H+t*(e-H) ≤ η then 1 else 0)) =
        (∫ _t : ℝ in 0..1, (0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have ht' : η < H+t*(e-H) := by
        rcases le_total H e with hs|hs
        · linarith only [h,mul_nonneg ht.1 (sub_nonneg.mpr hs)]
        · linarith only [he,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs)]
      simp only [ite_eq_right ht'.not_ge, mul_zero]
    rw [hz]
    simp
  · rw [ite_eq_right he]
    have hd : 0 < H-e := by linarith
    let r := (H-η)/(H-e)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h.le) hd.le
    have hr1 : r ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    have hiff (t : ℝ) : H+t*(e-H) ≤ η ↔ r ≤ t := by
      unfold r
      rw [div_le_iff₀ hd]
      constructor <;> intro ht <;> linarith only [ht]
    have hf : (fun t : ℝ => 2*t*(if H+t*(e-H) ≤ η then 1 else 0)) =
        (Ici r).indicator (fun t => 2*t) := by
      funext t
      by_cases ht : r ≤ t
      · rw [indicator_of_mem (show t ∈ Ici r from ht), ite_eq_left ((hiff t).mpr ht),mul_one]
      · rw [indicator_of_notMem (show t ∉ Ici r from ht),
          ite_eq_right (mt (hiff t).mp ht),mul_zero]
    have hi : Icc (0:ℝ) 1 ∩ Ici r = Icc r 1 := by
      ext t
      exact ⟨fun ht => ⟨ht.2,ht.1.2⟩, fun ht => ⟨⟨hr.trans ht.1,ht.2⟩,ht.1⟩⟩
    rw [hf,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ici, hi, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr1,intervalIntegral.integral_const_mul,integral_id]
    unfold r
    ring

theorem capIntegrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : Ω → ℝ) (he : Measurable e) (H η : ℝ) (h : η < H) :
    Integrable (fun x => if η < e x then 0 else 1-((H-η)/(H-e x))^2) μ := by
  have hm : Measurable (fun x => if η < e x then 0 else 1-((H-η)/(H-e x))^2) :=
    Measurable.ite (measurableSet_lt measurable_const he) measurable_const
      (measurable_const.sub ((measurable_const.div (measurable_const.sub he)).pow_const 2))
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  by_cases hx : η < e x
  · rw [ite_eq_left hx, abs_zero]
    exact zero_le_one
  · rw [ite_eq_right hx]
    have hd : 0 < H-e x := by linarith
    have h₁ : 0 ≤ (H-η)/(H-e x) := div_nonneg (sub_nonneg.mpr h.le) hd.le
    have h₂ : (H-η)/(H-e x) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    rw [abs_le]
    constructor <;> nlinarith only [h₁,h₂,sq_nonneg ((H-η)/(H-e x))]

theorem capMass (K : Set (ℝ × ℝ)) (μ : Measure K) [IsProbabilityMeasure μ]
    (δ a : ℝ) (_hsmall : δ ≤ 1/1000) (T : K → ℝ) (Y : K → ℝ × ℝ)
    (hb : ∀ x, 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧
      x.val = (2-δ,a)+T x • (Y x-(2-δ,a)))
    (mix : ∀ F : ℝ × (ℝ × ℝ) → ℝ, Measurable F →
      Integrable (fun x => F (T x,Y x)) μ →
      (∫ x, F (T x,Y x) ∂μ) = ∫ x, (∫ t : ℝ in 0..1, 2*t*F (t,Y x)) ∂μ)
    (η : ℝ) (hη1 : η < 3-δ) :
    (∫ x, (if η < 1+(Y x).1 then 0 else
      1-((3-δ-η)/(3-δ-(1+(Y x).1)))^2 : ℝ) ∂μ) = μ.real {x | x.val.1 ≤ -1+η} := by
  let F := fun z : ℝ × (ℝ × ℝ) =>
    if 3-δ+z.1*(1+z.2.1-(3-δ)) ≤ η then (1:ℝ) else 0
  let C := {x : K | x.val.1 ≤ -1+η}
  have hm : MeasurableSet C := measurableSet_le measurable_subtype_coe.fst measurable_const
  have hf : Measurable F := by
    have hc : Continuous (fun z : ℝ × (ℝ × ℝ) => 3-δ+z.1*(1+z.2.1-(3-δ))) := by fun_prop
    exact Measurable.ite (measurableSet_le hc.measurable measurable_const)
      measurable_const measurable_const
  have heq : (fun x => F (T x,Y x)) = C.indicator (fun _ => (1:ℝ)) := by
    funext x
    have he : x.val.1 = 2-δ+T x*((Y x).1-(2-δ)) := congrArg Prod.fst (hb x).2.2.2
    unfold F
    by_cases hx : x.val.1 ≤ -1+η
    · rw [indicator_of_mem (show x ∈ C from hx)]
      exact ite_eq_left (by linarith only [he,hx])
    · rw [indicator_of_notMem (show x ∉ C from hx)]
      exact ite_eq_right (by linarith only [he,hx])
  have hi : Integrable (fun x => F (T x,Y x)) μ := by
    rw [heq]
    exact (integrable_const (1:ℝ)).indicator hm
  have hmass := mix F hf hi
  rw [heq,integral_indicator_const _ hm,smul_eq_mul,mul_one] at hmass
  refine Eq.trans ?_ hmass.symm
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    (onRay (3-δ) η (1+(Y x).1) hη1).symm)

theorem transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → ℝ) (he : Measurable e) (δ : ℝ)
    (hi : Integrable e μ) (hi2 : Integrable (fun x => e x^2) μ)
    (h1 : (∫ x, e x ∂μ) = δ/2) (h2 : (∫ x, e x^2 ∂μ) = δ)
    (η H γ : ℝ) (hh : η < H)
    (hγ : (∫ x, (if η < e x then 0 else 1-((H-η)/(H-e x))^2 : ℝ) ∂μ) = γ)
    (b c k m n : ℝ)
    (test : ∀ v : ℝ, b * (if η < v then 1 else 0) +
        c * (if η < v then 0 else 1-((H-η)/(H-v))^2) ≤ k + m*v + n*v^2) :
    b*μ.real {x | η < e x} + c*γ ≤ k + m*(δ/2) + n*δ := by
  let B := {x | η < e x}
  have hm : MeasurableSet B := measurableSet_lt measurable_const he
  have heq : (fun x => if η < e x then 1 else (0:ℝ)) = B.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : η < e x
    · rw [ite_eq_left hx, indicator_of_mem (show x ∈ B from hx)]
    · rw [ite_eq_right hx, indicator_of_notMem (show x ∉ B from hx)]
  have ib : Integrable (fun x => if η < e x then 1 else (0:ℝ)) μ := by
    rw [heq]
    exact (integrable_const (1:ℝ)).indicator hm
  have hβ : (∫ x, (if η < e x then 1 else 0 : ℝ) ∂μ) = μ.real {x | η < e x} := by
    rw [heq, integral_indicator_const _ hm, smul_eq_mul, mul_one]
  have ic := capIntegrable μ e he H η hh
  have hab : Integrable (fun x => k+m*e x) μ := (integrable_const k).add (hi.const_mul m)
  have hx := integral_mono ((ib.const_mul b).add (ic.const_mul c))
    (hab.add (hi2.const_mul n)) (fun x => test (e x))
  change (∫ x, b * (if η < e x then 1 else 0) +
    c * (if η < e x then 0 else 1-((H-η)/(H-e x))^2) ∂μ) ≤
    (∫ x, k + m*e x + n*e x^2 ∂μ) at hx
  rwa [integral_add (ib.const_mul b) (ic.const_mul c), integral_add hab (hi2.const_mul n),
    integral_add (integrable_const k) (hi.const_mul m),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hβ,hγ,h1,h2] at hx

theorem shortSet (K : Set (ℝ × ℝ)) (μ : Measure K) (A δ a η : ℝ)
    (vol : ∀ S : Set K, A * μ.real S = volume.real ((fun x : K => x.val) '' S))
    (T : K → ℝ) (Y : K → ℝ × ℝ)
    (hb : ∀ x, 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧
      x.val = (2-δ,a)+T x • (Y x-(2-δ,a))) :
    ∃ B : Set (ℝ × ℝ), volume.real (K ∩ B) ≤ μ.real {x | η < 1+(Y x).1} * A ∧
      ∀ z ∈ K, z ∉ B → ∃ X Y t : ℝ, (X,Y) ∈ K ∧ X ≤ -1+η ∧
        0 ≤ t ∧ z = ((1-t)*(2-δ)+t*X, (1-t)*a+t*Y) := by
  let S := {x | η < 1+(Y x).1}
  let B := (fun x : K => x.val) '' S
  have hsub : B ⊆ K := by
    rintro z ⟨x,_,rfl⟩
    exact x.property
  refine ⟨B,?_,?_⟩
  · rw [inter_eq_right.mpr hsub,mul_comm]
    exact (vol S).symm.le
  · intro z hz hB
    let u : K := ⟨z,hz⟩
    have h : ¬ η < 1+(Y u).1 := fun ht => hB ⟨u,ht,rfl⟩
    obtain ⟨ht,_,hy,he⟩ := hb u
    refine ⟨(Y u).1,(Y u).2,T u,hy,by linarith,ht,?_⟩
    change u.val = _
    rw [he]
    apply Prod.ext
    · change 2-δ+T u*((Y u).1-(2-δ)) = (1-T u)*(2-δ)+T u*(Y u).1
      ring
    · change a+T u*((Y u).2-a) = (1-T u)*a+T u*(Y u).2
      ring

theorem capSet (K : Set (ℝ × ℝ)) (μ : Measure K) (A η : ℝ)
    (vol : ∀ S : Set K, A * μ.real S = volume.real ((fun x : K => x.val) '' S)) :
    volume.real (K ∩ {z | z ∈ K ∧ z.1 ≤ -1+η}) =
      μ.real {x | x.val.1 ≤ -1+η} * A := by
  have he : K ∩ {z | z ∈ K ∧ z.1 ≤ -1+η} =
      (fun x : K => x.val) '' {x | x.val.1 ≤ -1+η} := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨z,hz.1⟩,hz.2.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,x.property,hx⟩
  rw [he, ← vol,mul_comm]

/- The four probabilistic inputs of Inner.movingRadial, using the concrete
   restricted planar area, supplied by the radial mixture law. -/
theorem sectionLaw (K : Set (ℝ × ℝ)) (hc : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (A δ a : ℝ) (hsmall : δ ≤ 1/1000)
    (vol : ∀ S : Set K, A * μ.real S = volume.real ((fun x : K => x.val) '' S))
    (T : K → ℝ) (Y : K → ℝ × ℝ) (hy : Measurable Y)
    (hb : ∀ x, 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧
      x.val = (2-δ,a)+T x • (Y x-(2-δ,a)))
    (mix : ∀ F : ℝ × (ℝ × ℝ) → ℝ, Measurable F →
      Integrable (fun x => F (T x,Y x)) μ →
      (∫ x, F (T x,Y x) ∂μ) = ∫ x, (∫ t : ℝ in 0..1, 2*t*F (t,Y x)) ∂μ)
    (h1 : (∫ x, 1+(Y x).1 ∂μ) = δ/2) (h2 : (∫ x, (1+(Y x).1)^2 ∂μ) = δ) :
    ∃ β γ : ℝ → ℝ,
      (∀ c : ℝ, (∀ t : ℝ, 0 < t → t < 1 → β t ≤ c) → β 0 ≤ c) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 → ∀ b c k m n : ℝ,
        (∀ e : ℝ, b * (if η < e then 1 else 0) +
          c * (if η < e then 0 else 1 - ((3-δ-η) / (3-δ-e))^2) ≤
          k + m * e + n * e^2) →
        b * β η + c * γ η ≤ k + m * (δ / 2) + n * δ) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 → volume.real (K ∩ {z | z ∈ K ∧ z.1 ≤ -1+η}) = γ η*A) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 → ∃ B : Set (ℝ × ℝ), volume.real (K ∩ B) ≤ β η*A ∧
        ∀ z ∈ K, z ∉ B → ∃ X Y t : ℝ, (X,Y) ∈ K ∧ X ≤ -1+η ∧
          0 ≤ t ∧ z = ((1-t)*(2-δ)+t*X, (1-t)*a+t*Y)) := by
  let e := fun x => 1+(Y x).1
  have he : Measurable e := measurable_const.add hy.fst
  have hcont (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun x => f (Y x)) μ := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    apply (integrable_const C).mono' (hf.measurable.comp hy).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => hC _ (hb x).2.2.1)
  have hi : Integrable e μ := hcont (fun z => 1+z.1) (by fun_prop)
  have hi2 : Integrable (fun x => e x^2) μ := hcont (fun z => (1+z.1)^2) (by fun_prop)
  refine ⟨fun t => μ.real {x | t < e x}, fun t => μ.real {x | x.val.1 ≤ -1+t},
    survival μ e, ?_, fun η _ _ => capSet K μ A η vol,
    fun η _ _ => shortSet K μ A δ a η vol T Y hb⟩
  intro η _ hη1
  exact transfer μ e he δ hi hi2 h1 h2 η (3-δ) _ (by linarith)
    (capMass K μ δ a hsmall T Y hb mix η (by linarith))

end MX0017.Cap


open MeasureTheory Set
open scoped ENNReal

namespace MX0017.Triangle

/- Establish reflection invariance directly from real Lebesgue scaling. -/
theorem reflection (a : ℝ) :
    MeasurePreserving (fun t : ℝ => a - t) volume volume := by
  have hn : MeasurePreserving (fun t : ℝ => -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa only [abs_neg, abs_one, ENNReal.ofReal_one, one_smul, neg_one_mul] using
      Real.smul_map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume a).comp hn

/- A vertical triangle is the image of a compact rectangle. -/
theorem compactVertical (x y x₀ l u : ℝ) :
    IsCompact {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} := by
  let F (p : ℝ × ℝ) := ((1-p.1)*x+p.1*x₀, (1-p.1)*y+p.1*p.2)
  have hc : Continuous F := by
    unfold F
    exact (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_snd))
  have hi : {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} =
      F '' (Icc 0 1 ×ˢ Icc l u) := by
    ext z
    constructor
    · rintro ⟨r,q,hr,hr1,hl,hu,hz⟩
      exact ⟨(r,q), ⟨⟨hr,hr1⟩,hl,hu⟩, hz.symm⟩
    · rintro ⟨⟨r,q⟩, ⟨⟨hr,hr1⟩,hl,hu⟩, hz⟩
      exact ⟨r,q,hr,hr1,hl,hu,hz.symm⟩
  rw [hi]
  exact (isCompact_Icc.prod isCompact_Icc).image hc

theorem inSpan (x x₀ r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (1-r)*x+r*x₀ ∈ uIcc x x₀ := by
  rw [mem_uIcc]
  rcases le_total x x₀ with h | h
  · left
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h hr,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr1)]
  · right
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h hr,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr1)]

theorem inSpanParam (x x₀ t : ℝ) (hne : x ≠ x₀) (ht : t ∈ uIcc x x₀) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ t = (1-r)*x+r*x₀ := by
  rw [mem_uIcc] at ht
  rcases ht with ⟨hx,ht⟩ | ⟨hx,ht⟩
  · have hd : 0 < x₀-x := sub_pos.mpr (lt_of_le_of_ne (hx.trans ht) hne)
    let r := (t-x)/(x₀-x)
    have hm : r*(x₀-x) = t-x := div_mul_cancel₀ _ hd.ne'
    exact ⟨r, div_nonneg (sub_nonneg.mpr hx) hd.le,
      (div_le_iff₀ hd).mpr (by linarith), by linarith only [hm]⟩
  · have hd : 0 < x-x₀ := sub_pos.mpr (lt_of_le_of_ne (hx.trans ht) hne.symm)
    let r := (x-t)/(x-x₀)
    have hm : r*(x-x₀) = x-t := div_mul_cancel₀ _ hd.ne'
    exact ⟨r, div_nonneg (sub_nonneg.mpr ht) hd.le,
      (div_le_iff₀ hd).mpr (by linarith), by linarith only [hm]⟩

theorem fiberEmpty (x y x₀ l u t : ℝ) (ht : t ∉ uIcc x x₀) :
    Prod.mk t ⁻¹' {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro v ⟨r,q,hr,hr1,_,_,hz⟩
  have hx : t = (1-r)*x+r*x₀ := congrArg Prod.fst hz
  exact ht (hx.symm ▸ inSpan x x₀ r hr hr1)

theorem fiberAt (x y x₀ l u r : ℝ) (hne : x ≠ x₀) (hlu : l ≤ u)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Prod.mk ((1-r)*x+r*x₀) ⁻¹' {z : ℝ × ℝ | ∃ v q : ℝ,
        0 ≤ v ∧ v ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧ z = ((1-v)*x+v*x₀, (1-v)*y+v*q)} =
      Icc ((1-r)*y+r*l) ((1-r)*y+r*u) := by
  ext z
  constructor
  · rintro ⟨v,q,_,_,hl,hu,hz⟩
    have h₁ : (1-r)*x+r*x₀ = (1-v)*x+v*x₀ := congrArg Prod.fst hz
    have h₂ : z = (1-v)*y+v*q := congrArg Prod.snd hz
    have he : (v-r)*(x-x₀) = 0 := by linarith only [h₁]
    have hvr := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne))
    rw [hvr] at h₂
    exact ⟨by linarith only [h₂, mul_le_mul_of_nonneg_left hl hr],
      by linarith only [h₂, mul_le_mul_of_nonneg_left hu hr]⟩
  · rintro ⟨hl,hu⟩
    rcases hr.eq_or_lt with h | h
    · refine ⟨r,l,hr,hr1,le_rfl,hlu,?_⟩
      rw [← h] at hl hu ⊢
      exact Prod.ext rfl (show z = (1-(0:ℝ))*y+0*l by linarith only [hl,hu])
    · let q := (z-(1-r)*y)/r
      have hlq : l ≤ q := (le_div_iff₀ h).mpr (by linarith)
      have hqu : q ≤ u := (div_le_iff₀ h).mpr (by linarith)
      have hm : q*r = z-(1-r)*y := div_mul_cancel₀ _ h.ne'
      refine ⟨r,q,hr,hr1,hlq,hqu,?_⟩
      exact Prod.ext rfl (show z = (1-r)*y+r*q by linarith only [hm])

/- The reflected sections at t and x+x₀-t have complementary widths.
   The identity includes both endpoints of the interval. -/
theorem pairedWidths (x y x₀ l u : ℝ) (hne : x ≠ x₀) (hlu : l ≤ u)
    (S : Set (ℝ × ℝ))
    (hS : S = {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)}) (t : ℝ) :
    volume (Prod.mk t ⁻¹' S) + volume (Prod.mk (x+x₀-t) ⁻¹' S) =
      (uIcc x x₀).indicator (fun _ => ENNReal.ofReal (u-l)) t := by
  rw [hS]
  by_cases ht : t ∈ uIcc x x₀
  · rw [indicator_of_mem ht]
    obtain ⟨r,hr,hr1,heq⟩ := inSpanParam x x₀ t hne ht
    have href : x+x₀-t = (1-(1-r))*x+(1-r)*x₀ := by linarith only [heq]
    have hv := sub_nonneg.mpr hr1
    rw [href, heq, fiberAt x y x₀ l u r hne hlu hr hr1,
      fiberAt x y x₀ l u (1-r) hne hlu hv (by linarith),
      Real.volume_Icc, Real.volume_Icc]
    have hl : 0 ≤ (1-r)*y+r*u-((1-r)*y+r*l) := by
      linarith only [mul_le_mul_of_nonneg_left hlu hr]
    have hu : 0 ≤ (1-(1-r))*y+(1-r)*u-((1-(1-r))*y+(1-r)*l) := by
      linarith only [mul_le_mul_of_nonneg_left hlu hv]
    rw [← ENNReal.ofReal_add hl hu]
    congr 1
    ring
  · have href : x+x₀-t ∉ uIcc x x₀ := by
      rw [mem_uIcc] at ht ⊢
      rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact ht (Or.inl ⟨by linarith,by linarith⟩)
      · exact ht (Or.inr ⟨by linarith,by linarith⟩)
    rw [indicator_of_notMem ht, fiberEmpty x y x₀ l u t ht,
      fiberEmpty x y x₀ l u _ href, measure_empty, zero_add]

/- Tonelli with reflection about the horizontal midpoint gives exactly
   one rectangle after doubling the original area. -/
theorem areaByPairing (S : Set (ℝ × ℝ)) (hc : IsCompact S)
    (x x₀ w : ℝ) (hw : 0 ≤ w)
    (hpair : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' S) + volume (Prod.mk (x+x₀-t) ⁻¹' S) =
        (uIcc x x₀).indicator (fun _ => ENNReal.ofReal w) t) :
    volume.real S = |x-x₀| * (w/2) := by
  let f (t : ℝ) := volume (Prod.mk t ⁻¹' S)
  have hf : Measurable f := measurable_measure_prodMk_left hc.measurableSet
  have hm : (∫⁻ t : ℝ, f (x+x₀-t)) = ∫⁻ t : ℝ, f t :=
    (reflection (x+x₀)).lintegral_comp hf
  have hp : (fun t : ℝ => f t + f (x+x₀-t)) =
      (uIcc x x₀).indicator (fun _ => ENNReal.ofReal w) := funext hpair
  have hsum : volume S + volume S =
      ENNReal.ofReal w * ENNReal.ofReal |x₀-x| := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hc.measurableSet]
    change (∫⁻ t : ℝ, f t) + (∫⁻ t : ℝ, f t) = _
    calc
      _ = (∫⁻ t : ℝ, f t) + (∫⁻ t : ℝ, f (x+x₀-t)) := by rw [hm]
      _ = ∫⁻ t : ℝ, f t + f (x+x₀-t) := (lintegral_add_left hf _).symm
      _ = _ := by rw [hp, lintegral_indicator_const measurableSet_uIcc, Real.volume_interval]
  have hfinite : volume S ≠ ⊤ := hc.measure_lt_top.ne
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfinite hfinite, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm x₀ x] at hr
  rw [measureReal_def]
  linarith only [hr]

theorem verticalTriangleArea (x y x₀ l u : ℝ) (hlu : l ≤ u) :
    volume.real {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)} = |x-x₀| * ((u-l)/2) := by
  rcases eq_or_ne x x₀ with hx | hx
  · subst x₀
    have h0 : volume (({x} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hsub : {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x, (1-r)*y+r*q)} ⊆ ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      rintro z ⟨r,q,_,_,_,_,rfl⟩
      exact ⟨show (1-r)*x+r*x = x by ring, mem_univ _⟩
    rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero,
      sub_self, abs_zero, zero_mul]
  · exact areaByPairing _ (compactVertical x y x₀ l u) x x₀ (u-l) (sub_nonneg.mpr hlu)
      (pairedWidths x y x₀ l u hx hlu _ rfl)


/- The bounded outer measure used by the moving-section argument is
   Lebesgue outer area intersected with K.  Compactness ensures that
   every value being compared is finite. -/
theorem restrictedAreaLaws (K : Set (ℝ × ℝ)) (hc : IsCompact K) :
    (∀ U : Set (ℝ × ℝ), 0 ≤ volume.real (K ∩ U)) ∧
    (∀ U V : Set (ℝ × ℝ), U ⊆ V → volume.real (K ∩ U) ≤ volume.real (K ∩ V)) ∧
    (∀ B C D : Set (ℝ × ℝ), K ⊆ B ∪ C ∪ D →
      volume.real K ≤ volume.real (K ∩ B) + volume.real (K ∩ C) + volume.real (K ∩ D)) := by
  refine ⟨fun _ => measureReal_nonneg, ?_, ?_⟩
  · intro U V h
    have hf : volume (K ∩ V) < ⊤ := (measure_mono inter_subset_left).trans_lt hc.measure_lt_top
    exact measureReal_mono (fun _ hz => ⟨hz.1,h hz.2⟩) hf.ne
  · intro B C D h
    have heq : K ∩ B ∪ K ∩ C ∪ K ∩ D = K := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left, inter_eq_left.mpr h]
    calc
      volume.real K = volume.real (K ∩ B ∪ K ∩ C ∪ K ∩ D) := by rw [heq]
      _ ≤ volume.real (K ∩ B ∪ K ∩ C) + volume.real (K ∩ D) := measureReal_union_le _ _
      _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

theorem chordMem (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (x₀ l u q : ℝ) (hl : (x₀,l) ∈ K) (hu : (x₀,u) ∈ K)
    (hlq : l ≤ q) (hqu : q ≤ u) : (x₀,q) ∈ K := by
  rcases (hlq.trans hqu).eq_or_lt with h | h
  · rwa [show q = l by linarith]
  let t := (q-l)/(u-l)
  have hd := sub_pos.mpr h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlq) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hm : t*(u-l) = q-l := div_mul_cancel₀ _ hd.ne'
  have hz : ((1-t)*x₀+t*x₀,(1-t)*l+t*u) ∈ K :=
    hK hl hu (sub_nonneg.mpr ht1) ht (show 1-t+t = 1 by ring)
  rw [show (1-t)*x₀+t*x₀ = x₀ by ring, show (1-t)*l+t*u = q by linarith only [hm]] at hz
  exact hz

/- Exact htri input of MX0017.Inner.movingRadial for the bounded area.
   In the empty-section encoding l = u no base point need belong to K. -/
theorem restrictedVerticalTriangle (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (x₀ l u : ℝ) (hlu : l ≤ u) (hend : l < u → (x₀,l) ∈ K ∧ (x₀,u) ∈ K)
    (x y : ℝ) (hp : (x,y) ∈ K) :
    volume.real (K ∩ {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)}) = |x-x₀| * ((u-l)/2) := by
  let S := {z : ℝ × ℝ | ∃ r q : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ l ≤ q ∧ q ≤ u ∧
        z = ((1-r)*x+r*x₀, (1-r)*y+r*q)}
  have hS : volume.real S = |x-x₀| * ((u-l)/2) := verticalTriangleArea x y x₀ l u hlu
  change volume.real (K ∩ S) = _
  rcases hlu.eq_or_lt with h | h
  · have h0 : |x-x₀| * ((u-l)/2) = 0 := by rw [h]; ring
    rw [h0]
    exact measureReal_mono_null inter_subset_right (hS.trans h0)
      (compactVertical x y x₀ l u).measure_lt_top.ne
  · obtain ⟨hl,hu⟩ := hend h
    have hsub : S ⊆ K := by
      rintro z ⟨r,q,hr,hr1,hlq,hqu,rfl⟩
      have hq := chordMem K hK x₀ l u q hl hu hlq hqu
      exact hK hp hq (sub_nonneg.mpr hr1) hr (show 1-r+r = 1 by ring)
    rw [inter_eq_right.mpr hsub]
    exact hS

end MX0017.Triangle


open MeasureTheory Set
namespace MX0017.Free

theorem lowerArea (T H : ℝ) (ht : 0 < T) :
    (∫ z : ℝ in 0..T^2, 2*(T-Real.sqrt z)/H) = (2*T^3/3)/H := by
  have hs : (∫ z : ℝ in 0..T^2, Real.sqrt z) = 2*T^3/3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1/2)),
        Real.rpow_add_one (by positivity : T^2 ≠ 0),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le,
        Real.zero_rpow (by norm_num : (1:ℝ)/2+1 ≠ 0)]
    ring
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_sqrt.intervalIntegrable _ _), hs,
      intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem tailCube {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e : Ω → ℝ) (H g d δ : ℝ)
    (hH : 0 < H) (hg : g ≤ 1) (hd : 0 ≤ d)
    (hi : Integrable (fun x => e x ^ 2) μ)
    (hm : (∫ x, e x ^ 2 ∂μ) ≤ δ)
    (cap : ∀ t : ℝ, 0 < t → t < H →
      H*g ≤ H*μ.real {x | t < e x} + 2*t + d) :
    (H*g-d)^3 ≤ 12*H*δ := by
  have hδ : 0 ≤ δ := (integral_nonneg (fun x => sq_nonneg (e x))).trans hm
  by_cases hz : H*g-d ≤ 0
  · exact (show (H*g-d)^3 ≤ 0 by
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (H*g-d)) hz]).trans
        (by positivity)
  let T := (H*g-d)/2
  have ht : 0 < T := by unfold T; linarith
  have htH : T < H := by
    unfold T
    linarith only [hH,hd,mul_le_mul_of_nonneg_left hg hH.le]
  let f := fun x => min (e x ^ 2) (T ^ 2)
  let L := fun z : ℝ => μ.real {x | z ≤ f x}
  have hL : Antitone L := by
    intro x y hxy
    exact measureReal_mono (fun a ha => hxy.trans ha)
  have hif : Integrable f μ := hi.inf (integrable_const (T^2))
  have hupper : (∫ z : ℝ in 0..T^2, L z) ≤ δ := by
    rw [intervalIntegral.integral_of_le (sq_nonneg T)]
    have hl := hif.integral_eq_integral_Ioc_meas_le (M := T^2)
      (Filter.Eventually.of_forall fun x => le_min (sq_nonneg (e x)) (sq_nonneg T))
      (Filter.Eventually.of_forall fun x => min_le_right _ _)
    exact le_trans (le_of_eq hl.symm) ((integral_mono hif hi
      (fun x => min_le_left (e x ^ 2) (T ^ 2))).trans hm)
  have low : (∫ z : ℝ in 0..T^2, 2*(T-Real.sqrt z)/H) ≤ δ := by
    refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo (sq_nonneg T)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hL.intervalIntegrable ?_) hupper
    intro z hz
    have hr := Real.sq_sqrt hz.1.le
    have ha := Real.sqrt_pos.mpr hz.1
    have hb : Real.sqrt z < T := by nlinarith only [hz.2,hr,ht,ha]
    have hsub : μ.real {x | Real.sqrt z < e x} ≤ L z := by
      refine measureReal_mono ?_
      intro x hx
      change Real.sqrt z < e x at hx
      exact le_min (by nlinarith only [ha,hx,hr]) hz.2.le
    apply (div_le_iff₀ hH).mpr
    unfold T
    linarith only [cap _ ha (hb.trans htH),mul_le_mul_of_nonneg_left hsub hH.le]
  rw [lowerArea T H ht] at low
  have bound := (div_le_iff₀ hH).mp low
  unfold T at bound
  linarith only [bound]

theorem freeLoss (H g d δ r : ℝ)
    (hH : 0 < H) (hr : 0 ≤ r) (hr3 : r^3 = 12*δ/H^2)
    (hc : (H*g-d)^3 ≤ 12*H*δ) : g ≤ d/H + r := by
  have hroot : (H*r)^3 = 12*H*δ := by
    have eq := (eq_div_iff (by positivity : H^2 ≠ 0)).mp hr3
    linarith only [congrArg (fun y : ℝ => H*y) eq]
  have hle : H*g-d ≤ H*r := by
    by_contra! hn
    have hh : 0 ≤ H*r := by positivity
    have hs : (H*r)^2 < (H*g-d)^2 := by nlinarith only [hn,hh]
    have hc' := mul_lt_mul_of_pos_right hs (lt_of_le_of_lt hh hn)
    linarith only [hc,hroot,hc',mul_le_mul_of_nonneg_left hn.le (sq_nonneg (H*r))]
  rw [← sub_le_iff_le_add,le_div_iff₀ hH]
  linarith only [hle]
end MX0017.Free

namespace MX0017.Free
open MeasureTheory Set

theorem maximumArea (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ M : ℝ, 0 ≤ M ∧ IsGreatest
      {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} M := by
  let f := fun z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
    |(z.2.1.1-z.1.1)*(z.2.2.2-z.1.2)-(z.2.2.1-z.1.1)*(z.2.1.2-z.1.2)|/2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,hmax⟩ := (hc.prod (hc.prod hc)).exists_isMaxOn
    (hn.prod (hn.prod hn)) hf.continuousOn
  refine ⟨f (x,y,z),by unfold f; positivity,⟨x,hx,y,hy,z,hz,?_⟩,?_⟩
  · dsimp [f]
    ring
  · rintro m ⟨x',hx',y',hy',z',hz',he⟩
    have eq : m = f (x',y',z') := by dsimp [f]; linarith only [he]
    rw [eq]
    exact (isMaxOn_iff.mp hmax) (x',y',z') ⟨hx',hy',hz'⟩

theorem chordLoss (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hA : 0 < volume.real K) (μ : Measure K) [IsProbabilityMeasure μ]
    (uniform : ∀ S : Set K,
      volume.real K * μ.real S = volume.real ((fun v : K => v.val) '' S))
    (δ d a M : ℝ) (hsmall : δ ≤ 1/1000) (hd : 0 ≤ d) (hd2 : d^2 = δ)
    (hp : (2-δ,a) ∈ K)
    (hM : IsGreatest {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} M)
    (hm0 : 0 ≤ M) (T : K → ℝ) (Y : K → ℝ × ℝ) (hy : Measurable Y)
    (hb : ∀ x, 0 ≤ T x ∧ T x ≤ 1 ∧ Y x ∈ K ∧ x.val = (2-δ,a)+T x • (Y x-(2-δ,a)))
    (mix : ∀ F : ℝ × (ℝ × ℝ) → ℝ, Measurable F →
      Integrable (fun v => F (T v,Y v)) μ →
      (∫ v, F (T v,Y v) ∂μ) = ∫ v, (∫ t : ℝ in 0..1, 2*t*F (t,Y v)) ∂μ)
    (h1 : (∫ v, 1+(Y v).1 ∂μ) = δ/2) (h2 : (∫ v, (1+(Y v).1)^2 ∂μ) = δ) :
    ((3-δ)*(1-M/volume.real K)-d)^3 ≤ 12*(3-δ)*δ := by
  let e := fun v => 1+(Y v).1
  have he : Measurable e := measurable_const.add hy.fst
  have ie : Integrable e μ :=
    Rays.compactIntegral K hc μ Y hy (fun v => (hb v).2.2.1)
      (fun z => 1+z.1) (by fun_prop)
  have ie2 : Integrable (fun v => e v^2) μ :=
    Rays.compactIntegral K hc μ Y hy (fun v => (hb v).2.2.1)
      (fun z => (1+z.1)^2) (by fun_prop)
  have hH : 0 < 3-δ := by linarith
  apply tailCube μ e (3-δ) (1-M/volume.real K) d δ hH
    (sub_le_self _ (div_nonneg hm0 hA.le)) hd ie2 h2.le
  intro t ht hu
  let β := μ.real {v | t < e v}
  let γ := μ.real {v | v.val.1 ≤ -1+t}
  have hγ := (Inner.rayEstimates (3-δ) t δ d β γ ht.le hu hd hd2
    (Cap.transfer μ e he δ ie ie2 h1 h2 t (3-δ) γ hu
      (Cap.capMass K μ δ a hsmall T Y hb mix t hu))).2
  obtain ⟨w,l,u,hlu,hlen,chord,hend⟩ := Inner.compactChord K hc (-1+t)
  obtain ⟨pos,mono,cover⟩ := Triangle.restrictedAreaLaws K hc
  have het : -1+t < 2-δ := by linarith
  have hm := (Inner.sectionAreas K hv (2-δ) a (-1+t) l u w (volume.real K) β γ hp
    het hlu hlen chord hend (fun S => volume.real (K ∩ S)) pos mono cover
    (Triangle.restrictedVerticalTriangle K hv _ l u hlu (fun h => hend (by linarith)))
    (Cap.capSet K μ _ t uniform) (Cap.shortSet K μ _ δ a t uniform T Y hb)).2.1
  have hmax : (2-δ-(-1+t))*w ≤ M := by
    rcases le_or_gt w 0 with hw|hw
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr het.le) hw).trans hm0
    obtain ⟨hl,hr⟩ := hend hw
    apply hM.2
    refine ⟨(2-δ,a),hp,(-1+t,l),hl,(-1+t,u),hr,?_⟩
    change 2*((2-δ-(-1+t))*w) = |(-1+t-(2-δ))*(u-a)-(-1+t-(2-δ))*(l-a)|
    rw [show (-1+t-(2-δ))*(u-a)-(-1+t-(2-δ))*(l-a) =
      -(2-δ-(-1+t))*(u-l) by ring,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr het),
      abs_of_nonneg (sub_nonneg.mpr hlu),hlen]
    ring
  have hga : 1-β-γ ≤ M/volume.real K := (le_div_iff₀ hA).mpr (hm.trans hmax)
  change (3-δ)*(1-M/volume.real K) ≤ (3-δ)*β+2*t+d
  linarith only [mul_le_mul_of_nonneg_left hga hH.le,hγ]

end MX0017.Free

namespace MX0017.Free
/-- Largest-area triangle deficit, without any radial or area input. -/
theorem areaLoss (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hA : 0 < volume.real K)
    (m₁ : ∀ u v : ℝ, (∫ z in K, u*z.1 + v*z.2) = 0)
    (m₂ : ∀ u v : ℝ, (∫ z in K, (u*z.1 + v*z.2)^2) = volume.real K*((u^2+v^2/3)/2))
    (δ d a r : ℝ) (hsmall : δ ≤ 1/1000) (hd : 0 ≤ d) (hd2 : d^2 = δ)
    (hr : 0 ≤ r) (hr3 : r^3 = 12*δ/(3-δ)^2) (hp : (2-δ,a) ∈ K) :
    ∃ M : ℝ, IsGreatest {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} M ∧
       1-M/volume.real K ≤ d/(3-δ)+r := by
  obtain ⟨μ,hμ,uniform,hc₁,hc₂⟩ := Assemble.normalize K hc hA m₁ m₂
  obtain ⟨T,Y,ht,hy,hb,_,law⟩ := Rays.shiftedLaw K hc hv _ hp μ _ hA uniform
  have dx := Rays.direction K hc μ _ T Y ht hy hb law 1 0 (hc₁ _ _) (hc₂ _ _)
  have x1 : (∫ v, (Y v).1 ∂μ) = -(2-δ)/2 := by simpa using dx.1
  have x2 : (∫ v, (Y v).1^2 ∂μ) = 1 := by simpa using dx.2.1
  obtain ⟨e1,e2⟩ := Radial.deficitMoments μ (fun v => (Y v).1) δ
    (Rays.compactIntegral K hc μ Y hy (fun v => (hb v).2.2.1) Prod.fst continuous_fst)
    (Rays.compactIntegral K hc μ Y hy (fun v => (hb v).2.2.1)
      (fun z => z.1^2) (by fun_prop)) x1 x2
  obtain ⟨M,hm,hg⟩ := maximumArea K hc ⟨_,hp⟩
  exact ⟨M,hg,freeLoss (3-δ) (1-M/volume.real K) d δ r (by linarith) hr hr3
    (chordLoss K hc hv hA μ uniform δ d a M hsmall hd hd2 hp hg hm T Y hy hb
      (Rays.mix μ T Y ht hy law) e1 e2)⟩
end MX0017.Free


open Set
namespace MX0017.Support

theorem attainment (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hn : K.Nonempty)
    (δ : ℝ) (he : δ = 2-sSup (Prod.fst '' K)) :
    ∃ a : ℝ, (2-δ,a) ∈ K ∧ ∀ x y : ℝ, (x,y) ∈ K → x ≤ 2-δ := by
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hn continuous_fst.continuousOn
  have hg : IsGreatest (Prod.fst '' K) p.1 := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (isMaxOn_iff.mp hm) z hz
  have heq : 2-δ=p.1 := by rw [he,hg.csSup_eq]; ring
  rw [heq]
  exact ⟨p.2,hp,fun x y h => (isMaxOn_iff.mp hm) (x,y) h⟩

theorem cube (δ : ℝ) (hd : 0 ≤ δ) :
    0 ≤ δ^(1/3:ℝ) ∧ (δ^(1/3:ℝ))^3 = δ := by
  refine ⟨Real.rpow_nonneg hd _,?_⟩
  simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hd (by decide : (3:ℕ) ≠ 0)

theorem square (δ : ℝ) (hd : 0 ≤ δ) :
    0 ≤ δ^(1/2:ℝ) ∧ (δ^(1/2:ℝ))^2 = δ := by
  refine ⟨Real.rpow_nonneg hd _,?_⟩
  simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hd (by decide : (2:ℕ) ≠ 0)
end MX0017.Support


open MeasureTheory Set
open scoped ENNReal
namespace MX0017.Frame

theorem linear (a b r : ℝ) :
    IsLinearMap ℝ (fun z : ℝ × ℝ => (a*z.1+b*z.2,r*(a*z.2-b*z.1))) := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩
    apply Prod.ext
    · change a*(x+u)+b*(y+v)=(a*x+b*y)+(a*u+b*v)
      ring
    · change r*(a*(y+v)-b*(x+u))=r*(a*y-b*x)+r*(a*v-b*u)
      ring
  · rintro t ⟨x,y⟩
    apply Prod.ext
    · change a*(t*x)+b*(t*y)=t*(a*x+b*y)
      ring
    · change r*(a*(t*y)-b*(t*x))=t*(r*(a*y-b*x))
      ring

/-- A fixed unit vector (a,b) and its quarter-turn, using r = sqrt(3)/3.
The change of Haar normalization cancels in both moment equations. -/
theorem coordinates (a b r : ℝ) (hu : a^2+b^2=1) (hr : 3*r^2=1)
    (K : Set (ℝ × ℝ)) :
    let F := fun z : ℝ × ℝ => (a*z.1+b*z.2,r*(a*z.2-b*z.1))
    let G := fun z : ℝ × ℝ => (a*z.1-3*r*b*z.2,b*z.1+3*r*a*z.2)
    Function.LeftInverse G F ∧ Function.RightInverse G F ∧
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ × ℝ → ℝ,
      c * (∫ z in F '' K, f z) = ∫ z in K, f (F z) := by
  intro F G
  have left : Function.LeftInverse G F := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change a*(a*x+b*y)-3*r*b*(r*(a*y-b*x))=x
      linarith only [congrArg (fun t => t*x) hu,congrArg (fun t => t*b*(a*y-b*x)) hr]
    · change b*(a*x+b*y)+3*r*a*(r*(a*y-b*x))=y
      linarith only [congrArg (fun t => t*y) hu,congrArg (fun t => t*a*(a*y-b*x)) hr]
  have right : Function.RightInverse G F := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change a*(a*x-3*r*b*y)+b*(b*x+3*r*a*y)=x
      linarith only [congrArg (fun t => t*x) hu]
    · change r*(a*(b*x+3*r*a*y)-b*(a*x-3*r*b*y))=y
      linarith only [congrArg (fun t => 3*r^2*y*t) hu,congrArg (fun t => t*y) hr]
  have cf : Continuous F := by unfold F; fun_prop
  have cg : Continuous G := by unfold G; fun_prop
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := F, invFun := G, left_inv := left, right_inv := right,
      measurable_toFun := cf.measurable, measurable_invFun := cg.measurable }
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofBijective (IsLinearMap.mk' F (linear a b r)) ⟨left.injective,right.surjective⟩
  let μ : Measure (ℝ × ℝ) := volume
  have hμ : Measure.IsAddHaarMeasure μ := by
    unfold μ
    rw [Measure.volume_eq_prod]
    infer_instance
  have hn : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 := L.isUnit_det'.ne_zero
  let c := |(LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))⁻¹|
  have cp : 0 < c := abs_pos.mpr (inv_ne_zero hn)
  have he : μ.map e = ENNReal.ofReal c • μ :=
    μ.map_linearMap_addHaar_eq_smul_addHaar hn
  refine ⟨left,right,c,cp,?_⟩
  intro f
  have h := setIntegral_map_equiv (μ:=μ) e f (e '' K)
  rw [he, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal cp.le, smul_eq_mul,
    Set.preimage_image_eq _ e.injective] at h
  exact h

theorem transport (a b r : ℝ) (hu : a^2+b^2=1) (hr : 3*r^2=1)
    (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hA : 0 < volume.real K)
    (m₁ : ∀ u v : ℝ, (∫ z in K, u*z.1 + v*z.2) = 0)
    (m₂ : ∀ u v : ℝ, (∫ z in K, (u*z.1 + v*z.2)^2) = volume.real K*((u^2+v^2)/2)) :
    let F := fun z : ℝ × ℝ => (a*z.1+b*z.2,r*(a*z.2-b*z.1))
    let S := F '' K
    IsCompact S ∧ Convex ℝ S ∧ 0 < volume.real S ∧
    (∀ u v : ℝ, (∫ z in S, u*z.1 + v*z.2) = 0) ∧
    (∀ u v : ℝ, (∫ z in S, (u*z.1 + v*z.2)^2) = volume.real S*((u^2+v^2/3)/2)) := by
  intro F S
  obtain ⟨_,_,c,cp,h⟩ := coordinates a b r hu hr K
  have mass : c * volume.real S = volume.real K := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using h (fun _ => 1)
  have hlin : IsLinearMap ℝ F := linear a b r
  have forms (u v : ℝ) (z : ℝ × ℝ) :
      u*(F z).1 + v*(F z).2 = (u*a-v*r*b)*z.1+(u*b+v*r*a)*z.2 := by
    change u*(a*z.1+b*z.2)+v*(r*(a*z.2-b*z.1))=_
    ring
  have tr (f : ℝ × ℝ → ℝ) : c * (∫ z in S, f z) = ∫ z in K, f (F z) := h f
  refine ⟨hc.image (show Continuous F by unfold F; fun_prop), hv.is_linear_image hlin, ?_, ?_, ?_⟩
  · apply pos_of_mul_pos_right _ cp.le
    rwa [mass]
  · intro u v
    apply mul_left_cancel₀ cp.ne'
    rw [tr (fun z => u*z.1+v*z.2),mul_zero]
    simp only [forms]
    exact m₁ _ _
  · intro u v
    have e : (u*a-v*r*b)^2+(u*b+v*r*a)^2=u^2+v^2/3 := by
      calc
        _ = (u^2+v^2*r^2)*(a^2+b^2) := by ring
        _ = _ := by rw [hu,mul_one]; linarith only [congrArg (fun t => t*v^2) hr]
    apply mul_left_cancel₀ cp.ne'
    rw [tr (fun z => (u*z.1+v*z.2)^2),← mul_assoc,mass]
    simp only [forms]
    rw [m₂,e]
end MX0017.Frame


open MeasureTheory Set
open scoped ENNReal

namespace MX0017.Determinant

/- Establish reflection invariance directly from real Lebesgue scaling. -/
theorem reflection (a : ℝ) :
    MeasurePreserving (fun t : ℝ => a - t) volume volume := by
  have hn : MeasurePreserving (fun t : ℝ => -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa only [abs_neg, abs_one, ENNReal.ofReal_one, one_smul, neg_one_mul] using
      Real.smul_map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume a).comp hn

/- Reflection of horizontal coordinates pairs the widths of the open
   standard simplex. Endpoints have empty sections, including x = 0. -/
theorem unitWidths (S : Set (ℝ × ℝ))
    (hS : S = {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}) (t : ℝ) :
    volume (Prod.mk t ⁻¹' S) + volume (Prod.mk (1-t) ⁻¹' S) =
      (Ioo (0:ℝ) 1).indicator (fun _ => (1:ENNReal)) t := by
  have he (a : ℝ) (ha : a ≤ 0 ∨ 1 ≤ a) : volume (Prod.mk a ⁻¹' S) = 0 := by
    have hf : Prod.mk a ⁻¹' S = ∅ := by
      rw [hS]
      apply eq_empty_iff_forall_notMem.mpr
      intro b
      change ¬(0 < a ∧ 0 < b ∧ a+b < 1)
      rintro ⟨h₁,h₂,h₃⟩
      rcases ha with h|h <;> linarith
    rw [hf,measure_empty]
  have hi (a : ℝ) (ha : 0 < a) :
      volume (Prod.mk a ⁻¹' S) = ENNReal.ofReal (1-a) := by
    have hf : Prod.mk a ⁻¹' S = Ioo 0 (1-a) := by
      rw [hS]
      ext b
      change (0 < a ∧ 0 < b ∧ a+b < 1) ↔ 0 < b ∧ b < 1-a
      constructor
      · rintro ⟨_,hb,hab⟩
        exact ⟨hb, by linarith⟩
      · rintro ⟨hb,hba⟩
        exact ⟨ha,hb,by linarith⟩
    rw [hf,Real.volume_Ioo,sub_zero]
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · obtain ⟨h₁,h₂⟩ := ht
    rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) 1 from ⟨h₁,h₂⟩), hi t h₁,
      hi (1-t) (sub_pos.mpr h₂), sub_sub_cancel,
      ← ENNReal.ofReal_add (sub_nonneg.mpr h₂.le) h₁.le, sub_add_cancel, ENNReal.ofReal_one]
  · have ht' : t ≤ 0 ∨ 1 ≤ t := by
      rcases le_or_gt t 0 with h|h
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt (fun h' => ht ⟨h,h'⟩))
    have hr : 1-t ≤ 0 ∨ 1 ≤ 1-t := by
      rcases ht' with h|h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    rw [indicator_of_notMem ht, he t ht', he (1-t) hr, zero_add]

theorem unitArea :
    2 * volume.real {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1} = 1 := by
  let S := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) (measurable_const (a := (1:ℝ)))))
  let f (t : ℝ) := volume (Prod.mk t ⁻¹' S)
  have hf : Measurable f := measurable_measure_prodMk_left hS
  have hm : (∫⁻ t : ℝ, f (1-t)) = ∫⁻ t : ℝ, f t :=
    (reflection (1:ℝ)).lintegral_comp hf
  have hp : (fun t : ℝ => f t + f (1-t)) =
      (Ioo (0:ℝ) 1).indicator (fun _ => (1:ENNReal)) := funext (unitWidths S rfl)
  have hsum : volume S + volume S = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS]
    change (∫⁻ t : ℝ, f t) + (∫⁻ t : ℝ, f t) = _
    calc
      _ = (∫⁻ t : ℝ, f t) + (∫⁻ t : ℝ, f (1-t)) := by rw [hm]
      _ = ∫⁻ t : ℝ, f t + f (1-t) := (lintegral_add_left hf _).symm
      _ = _ := by
        rw [hp, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
          sub_zero, ENNReal.ofReal_one, one_mul]
  have hfinite : volume S ≠ ⊤ := by
    intro h
    rw [h,top_add] at hsum
    exact ENNReal.one_ne_top hsum.symm
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfinite hfinite, ENNReal.toReal_one] at hr
  exact (two_mul _).trans hr

/- Scaling a Borel or non-Borel set by a linear map and then translating.
   The Haar image formula includes singular matrices. -/
theorem affineArea (a b c d h k : ℝ) (S : Set (ℝ × ℝ)) :
    volume.real ((fun z : ℝ × ℝ => (-h,-k) + z) ⁻¹'
      ((fun p : ℝ × ℝ => (a*p.1+b*p.2, c*p.1+d*p.2)) '' S)) =
      |a*d-b*c| * volume.real S := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let L := Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a,b;c,d]
  have hL : (fun p : ℝ × ℝ => (a*p.1+b*p.2,c*p.1+d*p.2)) =
      (L : (ℝ × ℝ) → (ℝ × ℝ)) := by
    exact funext (fun p => (Matrix.toLin_finTwoProd_apply a b c d p).symm)
  have hd : LinearMap.det L = a*d-b*c := by
    unfold L
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
  rw [hL,measureReal_def,measure_preimage_add volume,volume.addHaar_image_linearMap,
    hd,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),measureReal_def]

/- Exactly the positive barycentric parameters used in the miss-set
   argument. There is no hypothesis of affine independence. -/
theorem barycentricArea (h a x₀ y₀ x y : ℝ) :
    2 * volume.real {z : ℝ × ℝ | ∃ l n t : ℝ, 0 < l ∧ 0 < n ∧ 0 < t ∧ l+n+t = 1 ∧
      z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
        |(x₀-h)*(y-a) - (x-h)*(y₀-a)| := by
  let S := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}
  have heq : {z : ℝ × ℝ | ∃ l n t : ℝ, 0 < l ∧ 0 < n ∧ 0 < t ∧ l+n+t = 1 ∧
      z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
      (fun z : ℝ × ℝ => (-h,-a) + z) ⁻¹'
        ((fun p : ℝ × ℝ => ((x₀-h)*p.1+(x-h)*p.2, (y₀-a)*p.1+(y-a)*p.2)) '' S) := by
    ext z
    constructor
    · rintro ⟨l,n,t,hl,hn,ht,h1,rfl⟩
      refine ⟨(n,t), ⟨hn,ht,show n+t < 1 by linarith⟩, ?_⟩
      apply Prod.ext
      · change (x₀-h)*n+(x-h)*t = -h+(l*h+n*x₀+t*x)
        rw [show l = 1-n-t by linarith]
        ring
      · change (y₀-a)*n+(y-a)*t = -a+(l*a+n*y₀+t*y)
        rw [show l = 1-n-t by linarith]
        ring
    · rintro ⟨⟨n,t⟩, hp, hz⟩
      change 0 < n ∧ 0 < t ∧ n+t < 1 at hp
      refine ⟨1-n-t,n,t,by linarith [hp.2.2],hp.1,hp.2.1,by ring,?_⟩
      have hx : (x₀-h)*n+(x-h)*t = -h+z.1 := congrArg Prod.fst hz
      have hy : (y₀-a)*n+(y-a)*t = -a+z.2 := congrArg Prod.snd hz
      apply Prod.ext
      · change z.1 = (1-n-t)*h+n*x₀+t*x
        linarith only [hx]
      · change z.2 = (1-n-t)*a+n*y₀+t*y
        linarith only [hy]
  rw [heq, affineArea]
  have hS : 2 * volume.real S = 1 := unitArea
  rw [mul_left_comm, hS, mul_one]


/- Two further geometric inputs of MX0017.Outer.outer_from_moments. -/
theorem boundedMissMono (K R : Set (ℝ × ℝ)) (hc : IsCompact K) (hR : R ⊆ K) :
    ∀ S : Set (ℝ × ℝ), S ⊆ R → volume.real S ≤ volume.real R := by
  intro S hs
  exact measureReal_mono hs ((measure_mono hR).trans_lt hc.measure_lt_top).ne

theorem positiveWeights (K : Set (ℝ × ℝ)) (hK : Convex ℝ K)
    (h a x₀ y₀ x y l n t : ℝ)
    (hp : (h,a) ∈ K) (hq : (x₀,y₀) ∈ K) (hz : (x,y) ∈ K)
    (hl : 0 < l) (hn : 0 < n) (ht : 0 < t) (hw : l+n+t = 1) :
    (l*h+n*x₀+t*x, l*a+n*y₀+t*y) ∈ K := by
  have hd := add_pos hl hn
  let r := l/(l+n)
  let s := n/(l+n)
  have hrs : r+s = 1 := by
    unfold r s
    rw [← add_div, div_self hd.ne']
  have hm : (r*h+s*x₀,r*a+s*y₀) ∈ K := hK hp hq
    (show 0 ≤ r from div_nonneg hl.le hd.le) (show 0 ≤ s from div_nonneg hn.le hd.le) hrs
  have hf : ((l+n)*(r*h+s*x₀)+t*x, (l+n)*(r*a+s*y₀)+t*y) ∈ K :=
    hK hm hz hd.le ht.le hw
  have hr : (l+n)*r = l := mul_div_cancel₀ _ hd.ne'
  have hs : (l+n)*s = n := mul_div_cancel₀ _ hd.ne'
  have he (c d : ℝ) : (l+n)*(r*c+s*d) = l*c+n*d := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hr, hs]
  rw [he,he] at hf
  exact hf


/- The open and closed standard simplices have equal measure.  Every
   section other than x = 0 has the same length for both conventions. -/
theorem unitAreaClosed :
    2 * volume.real {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} = 1 := by
  let S := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}
  let C := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) (measurable_const (a := (1:ℝ)))))
  have hC : MeasurableSet C :=
    (measurableSet_le (measurable_const (a := (0:ℝ))) measurable_fst).inter
      ((measurableSet_le (measurable_const (a := (0:ℝ))) measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) (measurable_const (a := (1:ℝ)))))
  have he : volume C = volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hC, Measure.prod_apply hS]
    apply lintegral_congr_ae
    have ha : ∀ᵐ n : ℝ ∂volume, n ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ha] with n hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h₁ : Prod.mk n ⁻¹' C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact h.not_ge ht.1
      have h₂ : Prod.mk n ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact h.not_gt ht.1
      rw [h₁,h₂]
    · have h₁ : Prod.mk n ⁻¹' C = Icc 0 (1-n) := by
        ext t
        change (0 ≤ n ∧ 0 ≤ t ∧ n+t ≤ 1) ↔ 0 ≤ t ∧ t ≤ 1-n
        constructor
        · rintro ⟨_,ht,hs⟩
          exact ⟨ht,by linarith⟩
        · rintro ⟨ht,hs⟩
          exact ⟨h.le,ht,by linarith⟩
      have h₂ : Prod.mk n ⁻¹' S = Ioo 0 (1-n) := by
        ext t
        change (0 < n ∧ 0 < t ∧ n+t < 1) ↔ 0 < t ∧ t < 1-n
        constructor
        · rintro ⟨_,ht,hs⟩
          exact ⟨ht,by linarith⟩
        · rintro ⟨ht,hs⟩
          exact ⟨h,ht,by linarith⟩
      rw [h₁,h₂,Real.volume_Icc,Real.volume_Ioo]
  have hs : 2 * (volume S).toReal = 1 := unitArea
  change 2 * (volume C).toReal = 1
  rwa [he]

theorem barycentricAreaClosed (h a x₀ y₀ x y : ℝ) :
    2 * volume.real {z : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
        |(x₀-h)*(y-a) - (x-h)*(y₀-a)| := by
  let S := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1}
  have heq : {z : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
      (fun z : ℝ × ℝ => (-h,-a) + z) ⁻¹'
        ((fun p : ℝ × ℝ => ((x₀-h)*p.1+(x-h)*p.2, (y₀-a)*p.1+(y-a)*p.2)) '' S) := by
    ext z
    constructor
    · rintro ⟨l,n,t,hl,hn,ht,h1,rfl⟩
      refine ⟨(n,t), ⟨hn,ht,show n+t ≤ 1 by linarith⟩, ?_⟩
      apply Prod.ext
      · change (x₀-h)*n+(x-h)*t = -h+(l*h+n*x₀+t*x)
        rw [show l = 1-n-t by linarith]
        ring
      · change (y₀-a)*n+(y-a)*t = -a+(l*a+n*y₀+t*y)
        rw [show l = 1-n-t by linarith]
        ring
    · rintro ⟨⟨n,t⟩, hp, hz⟩
      change 0 ≤ n ∧ 0 ≤ t ∧ n+t ≤ 1 at hp
      refine ⟨1-n-t,n,t,by linarith [hp.2.2],hp.1,hp.2.1,by ring,?_⟩
      have hx : (x₀-h)*n+(x-h)*t = -h+z.1 := congrArg Prod.fst hz
      have hy : (y₀-a)*n+(y-a)*t = -a+z.2 := congrArg Prod.snd hz
      apply Prod.ext
      · change z.1 = (1-n-t)*h+n*x₀+t*x
        linarith only [hx]
      · change z.2 = (1-n-t)*a+n*y₀+t*y
        linarith only [hy]
  rw [heq, affineArea]
  have hS : 2 * volume.real S = 1 := unitAreaClosed
  rw [mul_left_comm, hS, mul_one]


end MX0017.Determinant

namespace MX0017.Free
open MeasureTheory Set

/-- The determinant of the orthogonal frame followed by transverse
compression is r. The same factor multiplies the body's Lebesgue area. -/
theorem frameBodyArea (K : Set (ℝ × ℝ)) (a b r : ℝ) (hu : a^2+b^2=1) (hr : 0 < r) :
    volume.real ((fun z : ℝ × ℝ => (a*z.1+b*z.2,r*(a*z.2-b*z.1))) '' K) =
      r * volume.real K := by
  have hm := Determinant.affineArea a b (-r*b) (r*a) 0 0 K
  have hzero : (fun z : ℝ × ℝ => (-(0:ℝ),-(0:ℝ)) + z) = id := by
    funext z
    rw [neg_zero]
    exact zero_add z
  have hf : (fun z : ℝ × ℝ => (a*z.1+b*z.2,(-r*b)*z.1+(r*a)*z.2)) =
      (fun z : ℝ × ℝ => (a*z.1+b*z.2,r*(a*z.2-b*z.1))) := by
    funext z
    apply Prod.ext
    · rfl
    · change (-r*b)*z.1+(r*a)*z.2 = r*(a*z.2-b*z.1)
      ring
  have hd : a*(r*a)-b*(-r*b) = r := by
    linarith only [congrArg (fun t : ℝ => r*t) hu]
  rw [hzero,Set.preimage_id,hf,hd,abs_of_pos hr] at hm
  exact hm

/-- Doubled areas are computed using the original vertex determinants,
including collinear triples. -/
theorem frameDoubled (a b r : ℝ) (hu : a^2+b^2=1) (hr : 0 < r)
    (x y z : ℝ × ℝ) :
    let F := fun p : ℝ × ℝ => (a*p.1+b*p.2,r*(a*p.2-b*p.1))
    |((F y).1-(F x).1)*((F z).2-(F x).2)-((F z).1-(F x).1)*((F y).2-(F x).2)| =
      r * |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| := by
  intro F
  have he : ((F y).1-(F x).1)*((F z).2-(F x).2)-((F z).1-(F x).1)*((F y).2-(F x).2) =
      r*((y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)) := by
    dsimp only [F]
    calc
      _ = r*(a^2+b^2)*((y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)) := by ring
      _ = _ := by rw [hu,mul_one]
  rw [he,abs_mul,abs_of_pos hr]

/-- The maximum and the ambient area transform by identical positive
factors. In particular the relative maximum area is independent of the frame. -/
theorem frameMaximumRatio (K : Set (ℝ × ℝ)) (a b r M : ℝ)
    (hu : a^2+b^2=1) (hr : 0 < r)
    (hM : IsGreatest {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} M) :
    let F := fun p : ℝ × ℝ => (a*p.1+b*p.2,r*(a*p.2-b*p.1))
    let S := F '' K
    IsGreatest {m : ℝ | ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} (r*M) ∧
    (r*M)/volume.real S = M/volume.real K := by
  intro F S
  have hd (x y z : ℝ × ℝ) :
      |((F y).1-(F x).1)*((F z).2-(F x).2)-((F z).1-(F x).1)*((F y).2-(F x).2)| =
        r * |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| :=
    frameDoubled a b r hu hr x y z
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨x,hx,y,hy,z,hz,hxy⟩ := hM.1
    refine ⟨F x,⟨x,hx,rfl⟩,F y,⟨y,hy,rfl⟩,F z,⟨z,hz,rfl⟩,?_⟩
    rw [hd x y z,← hxy]
    ring
  · rintro m ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,hm⟩
    have hle : |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| / 2 ≤ M :=
      hM.2 ⟨x,hx,y,hy,z,hz,by ring⟩
    rw [hd x y z] at hm
    linarith only [hm,mul_le_mul_of_nonneg_left hle hr.le]
  · have harea : volume.real S = r*volume.real K := frameBodyArea K a b r hu hr
    rw [harea,mul_div_mul_left _ _ hr.ne']

/-- Physical coordinates, any prescribed unit direction, and the
deficit of an actual largest inscribed triangle. -/
theorem areaLossPhysical (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hA : 0 < volume.real K)
    (m₁ : ∀ u v : ℝ, (∫ z in K, u*z.1 + v*z.2) = 0)
    (m₂ : ∀ u v : ℝ, (∫ z in K, (u*z.1 + v*z.2)^2) = volume.real K*((u^2+v^2)/2))
    (a b : ℝ) (hu : a^2+b^2=1) (δ : ℝ)
    (he : δ = 2-sSup ((fun z : ℝ × ℝ => a*z.1+b*z.2) '' K))
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/1000) :
    ∃ M : ℝ, IsGreatest {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} M ∧
       1-M/volume.real K ≤ δ^(1/2:ℝ)/(3-δ)+(12*δ/(3-δ)^2)^(1/3:ℝ) := by
  let r := Real.sqrt 3 / 3
  have hr : 3*r^2 = 1 := by
    unfold r
    linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hrp : 0 < r := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  let F := fun z : ℝ × ℝ => (a*z.1+b*z.2,r*(a*z.2-b*z.1))
  let S := F '' K
  have hS : δ = 2-sSup (Prod.fst '' S) := by
    unfold S
    rw [Set.image_image]
    exact he
  obtain ⟨hc',hv',hA',m₁',m₂'⟩ := Frame.transport a b r hu hr K hc hv hA m₁ m₂
  obtain ⟨z,hp,_⟩ := Support.attainment S hc' (nonempty_of_measureReal_ne_zero hA'.ne') δ hS
  obtain ⟨hd,hd2⟩ := Support.square δ hδ
  obtain ⟨ht,ht3⟩ := Support.cube (12*δ/(3-δ)^2)
    (div_nonneg (mul_nonneg (by norm_num) hδ) (sq_nonneg _))
  obtain ⟨N,hN,hg⟩ := areaLoss S hc' hv' hA' m₁' m₂' δ _ z _ hsmall hd hd2 ht ht3 hp
  obtain ⟨M,_,hM⟩ := maximumArea K hc (nonempty_of_measureReal_ne_zero hA.ne')
  obtain ⟨hN',heq⟩ := frameMaximumRatio K a b r M hu hrp hM
  have hNM : N = r*M := hN.unique hN'
  rw [hNM] at hg
  have ratio : (r*M)/volume.real S = M/volume.real K := heq
  rw [ratio] at hg
  exact ⟨M,hM,hg⟩

end MX0017.Free


/-
MX-0017, v3, Sections 5 and 6. The isolated checker accepts only Mathlib
imports. The final two theorems take the exact signatures of the sibling
declarations as explicit arguments. The parameter K below is a subset of
the compressed plane, where physical coordinates are (x,√3 y).
-/

open MeasureTheory

namespace MX0017.Sharp

/-- Compactness of every closed barycentric triangle, including
degenerate triples. It gives finiteness for the comparison of real areas. -/
theorem closed_triangle_compact (x y z u v w : ℝ) :
    IsCompact {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      p = (l*x+n*y+t*z,l*u+n*v+t*w)} := by
  let B : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
    {q : ℝ × ℝ | q.1+q.2 ≤ 1}
  let F := fun q : ℝ × ℝ =>
    ((1-q.1-q.2)*x+q.1*y+q.2*z,(1-q.1-q.2)*u+q.1*v+q.2*w)
  have hc : IsCompact B := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have hm : Continuous (fun q : ℝ × ℝ => 1-q.1-q.2) :=
    (continuous_const.sub continuous_fst).sub continuous_snd
  have hf : Continuous F :=
    (((hm.mul continuous_const).add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const)).prodMk
    (((hm.mul continuous_const).add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const))
  have h : {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      p = (l*x+n*y+t*z,l*u+n*v+t*w)} = F '' B := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨l,n,t,hl,hn,ht,hs,rfl⟩
      refine ⟨(n,t),⟨⟨⟨hn,by change n ≤ 1; linarith⟩,⟨ht,by change t ≤ 1; linarith⟩⟩,
        by change n+t ≤ 1; linarith⟩, ?_⟩
      dsimp only [F]
      rw [show 1-n-t=l by linarith only [hs]]
    · rintro ⟨⟨n,t⟩,⟨⟨⟨hn,_⟩,⟨ht,_⟩⟩,hs⟩,rfl⟩
      change n+t ≤ 1 at hs
      exact ⟨1-n-t,n,t,by linarith only [hs],hn,ht,by ring,rfl⟩
  rw [h]
  exact hc.image hf

/-- For a compact convex body with a determinant bound on all triples,
any translate of an r-fold dilation of any inscribed triangle that covers
the body forces the area comparison. -/
theorem covering_area (K : Set (ℝ × ℝ)) (M : ℝ)
    (hclosed : ∀ h a x₀ y₀ x y : ℝ,
      2 * volume.real {z : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
        |(x₀-h)*(y-a) - (x-h)*(y₀-a)|)
    (hd : ∀ x y z u v w : ℝ, (x,u) ∈ K → (y,v) ∈ K → (z,w) ∈ K →
        |(y-x)*(w-u)-(z-x)*(v-u)| ≤ 2*M)
    (r x y z u v w f g : ℝ) (hx : (x,u) ∈ K) (hy : (y,v) ∈ K) (hz : (z,w) ∈ K)
    (hsub : K ⊆ {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      p = (l*(f+r*x)+n*(f+r*y)+t*(f+r*z),l*(g+r*u)+n*(g+r*v)+t*(g+r*w))}) :
    volume.real K ≤ r^2*M := by
  have hc := closed_triangle_compact (f+r*x) (f+r*y) (f+r*z)
    (g+r*u) (g+r*v) (g+r*w)
  have hle := measureReal_mono (μ := volume) hsub hc.measure_lt_top.ne
  have hvol := hclosed (f+r*x) (g+r*u) (f+r*y) (g+r*v) (f+r*z) (g+r*w)
  have he : ((f+r*y)-(f+r*x))*((g+r*w)-(g+r*u)) -
      ((f+r*z)-(f+r*x))*((g+r*v)-(g+r*u)) =
      r^2*((y-x)*(w-u)-(z-x)*(v-u)) := by ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg r)] at hvol
  linarith only [hle,hvol,mul_le_mul_of_nonneg_left (hd x y z u v w hx hy hz) (sq_nonneg r)]

/-- The pentagon fits in a translate of twice its apex-base triangle.
This supplies an explicit member of the feasible set before taking the infimum. -/
theorem pentagon_cover (b a c h : ℝ) (K : Set (ℝ × ℝ))
    (hb : 0 < b) (hu : b ≤ 1) (ha : 0 < a) (hc : 0 < c)
    (hK : ∀ x y : ℝ, (x,y) ∈ K ↔ ∃ s z : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ -s ≤ z ∧ z ≤ s ∧ -b ≤ z ∧ z ≤ b ∧
      x = h-a*s ∧ y = c*z) :
    ∃ x y z u v w f g : ℝ, (x,u) ∈ K ∧ (y,v) ∈ K ∧ (z,w) ∈ K ∧
      0 < |(y-x)*(w-u)-(z-x)*(v-u)| ∧
      K ⊆ {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        p = (l*(f+2*x)+n*(f+2*y)+t*(f+2*z),l*(g+2*u)+n*(g+2*v)+t*(g+2*w))} := by
  refine ⟨h,h-a,h-a,0,c*b,c*(-b),a-h,0,?_,?_,?_,?_,?_⟩
  · exact (hK _ _).mpr ⟨0,0,le_rfl,zero_le_one,by norm_num,le_rfl,
      neg_nonpos.mpr hb.le,hb.le,by ring,by ring⟩
  · exact (hK _ _).mpr ⟨1,b,zero_le_one,le_rfl,by linarith,hu,
      neg_le_self hb.le,le_rfl,by ring,rfl⟩
  · exact (hK _ _).mpr ⟨1,-b,zero_le_one,le_rfl,neg_le_neg hu,by linarith,
      le_rfl,neg_le_self hb.le,by ring,rfl⟩
  · rw [show (h-a-h)*(c*(-b)-0)-(h-a-h)*(c*b-0)=2*a*b*c by ring]
    positivity
  · rintro ⟨x,y⟩ hxy
    obtain ⟨s,z,hs,hs',_,_,hl,hr,rfl,rfl⟩ := (hK x y).mp hxy
    have hlo : -1 ≤ z/b := (le_div_iff₀ hb).mpr (by linarith only [hl])
    have hhi : z/b ≤ 1 := (div_le_iff₀ hb).mpr (by linarith only [hr])
    refine ⟨(1-s)/2,(1+s+z/b)/4,(1+s-z/b)/4,
      by linarith only [hs'],by linarith only [hs,hlo],
      by linarith only [hs,hhi],by ring,?_⟩
    apply Prod.ext
    · dsimp only
      ring
    · dsimp only
      field_simp
      ring

/-- Lower bound for the infimum over all inscribed nondegenerate triangles
and all translations, with no minimizer assumption. -/
theorem pentagon_infimum (t b a c h M : ℝ) (K : Set (ℝ × ℝ))
    (hb : 0 < b) (hu : b ≤ 1) (ha : 0 < a) (hc : 0 < c)
    (hK : ∀ x y : ℝ, (x,y) ∈ K ↔ ∃ s z : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ -s ≤ z ∧ z ≤ s ∧ -b ≤ z ∧ z ≤ b ∧
      x = h-a*s ∧ y = c*z)
    (hclosed : ∀ h a x₀ y₀ x y : ℝ,
      2 * volume.real {z : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
        |(x₀-h)*(y-a) - (x-h)*(y₀-a)|)
    (hd : ∀ x y z u v w : ℝ, (x,u) ∈ K → (y,v) ∈ K → (z,w) ∈ K →
        |(y-x)*(w-u)-(z-x)*(v-u)| ≤ 2*M)
    (hr : ∀ r : ℝ, 0 ≤ r → volume.real K ≤ r^2*M → t/3 ≤ r-1)
    (L : Set ℝ)
    (hL : ∀ r, r ∈ L ↔ 1 ≤ r ∧ ∃ x y z u v w f g : ℝ,
      (x,u) ∈ K ∧ (y,v) ∈ K ∧ (z,w) ∈ K ∧ 0 < |(y-x)*(w-u)-(z-x)*(v-u)| ∧
      K ⊆ {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        p = (l*(f+r*x)+n*(f+r*y)+t*(f+r*z),l*(g+r*u)+n*(g+r*v)+t*(g+r*w))}) :
    2 ∈ L ∧ t/3 ≤ sInf L-1 := by
  have h2 : (2 : ℝ) ∈ L := (hL 2).mpr
    ⟨by norm_num,pentagon_cover b a c h K hb hu ha hc hK⟩
  refine ⟨h2, ?_⟩
  rw [le_sub_iff_add_le]
  apply le_csInf ⟨2,h2⟩
  intro r hrl
  obtain ⟨hr1,x,y,z,u,v,w,f,g,hx,hy,hz,_,hsub⟩ := (hL r).mp hrl
  have he := covering_area K M hclosed hd r x y z u v w f g hx hy hz hsub
  exact le_sub_iff_add_le.mp (hr r (zero_le_one.trans hr1) he)

/-- For a convex body it suffices to check its three vertices. -/
theorem inscribed_iff (S : Set (ℝ × ℝ)) (hv : Convex ℝ S) (x y z u v w : ℝ) :
    {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      p = (l*x+n*y+t*z,l*u+n*v+t*w)} ⊆ S ↔
      (x,u) ∈ S ∧ (y,v) ∈ S ∧ (z,w) ∈ S := by
  constructor
  · intro h
    exact ⟨h ⟨1,0,0,zero_le_one,le_rfl,le_rfl,by norm_num,by simp⟩,
      h ⟨0,1,0,le_rfl,zero_le_one,le_rfl,by norm_num,by simp⟩,
      h ⟨0,0,1,le_rfl,le_rfl,zero_le_one,by norm_num,by simp⟩⟩
  · rintro ⟨hx,hy,hz⟩ _ ⟨l,n,t,hl,hn,ht,hs,rfl⟩
    rcases (add_nonneg hl hn).eq_or_lt with h | h
    · have hl' : l = 0 := by linarith only [hl,hn,h]
      have hn' : n = 0 := by linarith only [hl,hn,h]
      have ht' : t = 1 := by linarith only [hs,h]
      simpa only [hl',hn',ht',zero_mul,one_mul,zero_add] using hz
    · have hsum : l/(l+n)+n/(l+n)=1 := by rw [← add_div,div_self h.ne']
      have hmid : (l/(l+n)*x+n/(l+n)*y,l/(l+n)*u+n/(l+n)*v) ∈ S :=
        hv hx hy (div_nonneg hl h.le) (div_nonneg hn h.le) hsum
      have hend : ((l+n)*(l/(l+n)*x+n/(l+n)*y)+t*z,
          (l+n)*(l/(l+n)*u+n/(l+n)*v)+t*w) ∈ S := hv hmid hz h.le ht hs
      have hfix (a b : ℝ) : (l+n)*(l/(l+n)*a+n/(l+n)*b) = l*a+n*b := by
        rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
      rw [hfix,hfix] at hend
      exact hend

/-- A translated dilation acts on the entire closed triangle. -/
theorem translated_triangle (x y z u v w f g r : ℝ) :
    (fun p : ℝ × ℝ => (f+r*p.1,g+r*p.2)) ''
      {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        p = (l*x+n*y+t*z,l*u+n*v+t*w)} =
      {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        p = (l*(f+r*x)+n*(f+r*y)+t*(f+r*z),l*(g+r*u)+n*(g+r*v)+t*(g+r*w))} := by
  have ha (l n t : ℝ) (hs : l+n+t = 1) (a b d e : ℝ) :
      e+r*(l*a+n*b+t*d) = l*(e+r*a)+n*(e+r*b)+t*(e+r*d) := by
    linarith only [congrArg (fun q : ℝ => q*e) hs]
  apply Set.ext
  intro p
  constructor
  · rintro ⟨_,⟨l,n,t,hl,hn,ht,hs,rfl⟩,rfl⟩
    exact ⟨l,n,t,hl,hn,ht,hs,Prod.ext (ha l n t hs x y z f) (ha l n t hs u v w g)⟩
  · rintro ⟨l,n,t,hl,hn,ht,hs,rfl⟩
    exact ⟨(l*x+n*y+t*z,l*u+n*v+t*w),⟨l,n,t,hl,hn,ht,hs,rfl⟩,
      Prod.ext (ha l n t hs x y z f) (ha l n t hs u v w g)⟩

/-- Translate the parameterized feasible set into the geometric
definition using actual containment and positive Lebesgue area. -/
theorem geometric_radii (S : Set (ℝ × ℝ)) (hv : Convex ℝ S)
    (hclosed : ∀ h a x₀ y₀ x y : ℝ,
      2 * volume.real {z : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
        |(x₀-h)*(y-a) - (x-h)*(y₀-a)|)
    (L : Set ℝ)
    (hL : ∀ r, r ∈ L ↔ 1 ≤ r ∧ ∃ x y z u v w f g : ℝ,
      (x,u) ∈ S ∧ (y,v) ∈ S ∧ (z,w) ∈ S ∧ 0 < |(y-x)*(w-u)-(z-x)*(v-u)| ∧
      S ⊆ {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        q = (l*(f+r*x)+n*(f+r*y)+t*(f+r*z),l*(g+r*u)+n*(g+r*v)+t*(g+r*w))}) :
    ∀ r, r ∈ L ↔ 1 ≤ r ∧ ∃ (x y z u v w f g : ℝ) (U : Set (ℝ × ℝ)),
      U = {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        q = (l*x+n*y+t*z,l*u+n*v+t*w)} ∧
      0 < volume.real U ∧ U ⊆ S ∧ S ⊆ (fun q : ℝ × ℝ => (f+r*q.1,g+r*q.2)) '' U := by
  intro r
  rw [hL]
  constructor
  · rintro ⟨hr,x,y,z,u,v,w,f,g,hx,hy,hz,hdet,hsub⟩
    refine ⟨hr,x,y,z,u,v,w,f,g,_,rfl,?_,(inscribed_iff S hv x y z u v w).mpr
      ⟨hx,hy,hz⟩,?_⟩
    · linarith only [hdet,hclosed x u y v z w]
    · rw [translated_triangle]
      exact hsub
  · rintro ⟨hr,x,y,z,u,v,w,f,g,_,rfl,harea,hsub,hout⟩
    obtain ⟨hx,hy,hz⟩ := (inscribed_iff S hv x y z u v w).mp hsub
    rw [translated_triangle] at hout
    exact ⟨hr,x,y,z,u,v,w,f,g,hx,hy,hz,
      by linarith only [harea,hclosed x u y v z w],hout⟩

/-- Geometric counterexamples to every p > 1/3 at arbitrary deficit
cutoffs. The three inputs are exactly pentagon_power, pentagon_body and
MX0017.Determinant.barycentricAreaClosed. The feasible radii refer to
triangles with vertices in S. Convexity puts their convex hulls in S. -/
theorem pentagon_result
    (hpower : ∀ (p C cap : ℝ) (_hp : 1/3 < p) (_hC : 0 < C) (_hcap : 0 < cap),
    ∃ (t b i₀ i₁ i₂ j h a c δ A M : ℝ) (K : ℝ → ℝ → Prop),
      0 < t ∧ t ≤ 1/4 ∧ b = 1-t ∧
      i₀ = b - b^2/2 ∧ i₁ = b/2 - b^3/6 ∧ i₂ = b/3 - b^4/12 ∧
      j = b^4/4 + (1-b)*b^3 ∧ 0 < i₀ ∧ 0 < a ∧ 0 < c ∧
      h*i₀ = a*i₁ ∧ h^2*i₀ - 2*h*a*i₁ + a^2*i₂ = i₀/2 ∧ 2*c^2*j = i₀ ∧
      (∀ x y : ℝ, K x y ↔ ∃ s z : ℝ,
        0 ≤ s ∧ s ≤ 1 ∧ -s ≤ z ∧ z ≤ s ∧ -b ≤ z ∧ z ≤ b ∧
        x = h-a*s ∧ y = c*z) ∧ K h 0 ∧ (∀ x y, K x y → x ≤ h) ∧
      δ = 2-h ∧ 0 < δ ∧ δ ≤ cap ∧ t^3/6 ≤ δ ∧ δ ≤ 16*t^3 ∧
      (¬ ∀ x y : ℝ, -1 ≤ x → x+3*y ≤ 2 → x-3*y ≤ 2 →
        K ((1-C*δ^p)*x) ((1-C*δ^p)*y)) ∧
      A = 2*i₀*a*c ∧ M = b*a*c ∧ 0 < M ∧ M ≤ A ∧
      (∃ x y z u v w : ℝ, K x u ∧ K y v ∧ K z w ∧
        (y-x)*(w-u)-(z-x)*(v-u) = 2*M) ∧
      (∀ x y z u v w : ℝ, K x u → K y v → K z w →
        |(y-x)*(w-u)-(z-x)*(v-u)| ≤ 2*M) ∧
      1-M/A = t/(1+t) ∧ C*δ^p < 1-M/A ∧ C*δ^p < t/3 ∧
      (∀ r : ℝ, 0 ≤ r → A ≤ r^2*M → t/3 ≤ r-1))
    (hbody : ∀ (b a c h i₀ i₁ i₂ j : ℝ) (K : ℝ → ℝ → Prop)
    (_hb : 0 < b) (_hu : b ≤ 1) (_ha : 0 < a) (_hc : 0 < c)
    (_h₀ : i₀ = b-b^2/2) (_h₁ : i₁ = b/2-b^3/6)
    (_h₂ : i₂ = b/3-b^4/12) (_hj : j = b^4/4+(1-b)*b^3)
    (_hm : h*i₀ = a*i₁) (_hx : h^2*i₀ - 2*h*a*i₁ + a^2*i₂ = i₀/2)
    (_hy : 2*c^2*j = i₀)
    (_hK : ∀ x y : ℝ, K x y ↔ ∃ s z : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ -s ≤ z ∧ z ≤ s ∧ -b ≤ z ∧ z ≤ b ∧
      x = h-a*s ∧ y = c*z) (S : Set (ℝ × ℝ))
    (_hS : S = {p : ℝ × ℝ | K p.1 p.2}),
    IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
    volume.real S = 2*i₀*a*c ∧
    (∫ p in S, p.1) = 0 ∧ (∫ p in S, p.2) = 0 ∧
    (∫ p in S, p.1^2) = (2*i₀*a*c)/2 ∧
    (∫ p in S, p.1*p.2) = 0 ∧ (∫ p in S, p.2^2) = (2*i₀*a*c)/6)
    (hclosed : ∀ (h a x₀ y₀ x y : ℝ),
    2 * volume.real {z : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
      z = (l*h+n*x₀+t*x,l*a+n*y₀+t*y)} =
        |(x₀-h)*(y-a) - (x-h)*(y₀-a)|)
    (p C cap : ℝ) (hp : 1/3 < p) (hC : 0 < C) (hcap : 0 < cap) :
    ∃ (δ h M : ℝ) (S : Set (ℝ × ℝ)) (L : Set ℝ),
      IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ 0 < volume.real S ∧
      (∫ z in S, z.1) = 0 ∧ (∫ z in S, z.2) = 0 ∧
      (∫ z in S, z.1^2) = volume.real S/2 ∧ (∫ z in S, z.1*z.2) = 0 ∧
      (∫ z in S, z.2^2) = volume.real S/6 ∧
      (h,0) ∈ S ∧ (∀ z ∈ S, z.1 ≤ h) ∧ δ = 2-h ∧ 0 < δ ∧ δ ≤ cap ∧
      (¬ ∀ x y : ℝ, -1 ≤ x → x+3*y ≤ 2 → x-3*y ≤ 2 →
        ((1-C*δ^p)*x,(1-C*δ^p)*y) ∈ S) ∧
      0 < M ∧
      (∃ x y z u v w : ℝ, (x,u) ∈ S ∧ (y,v) ∈ S ∧ (z,w) ∈ S ∧
        volume.real {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
          q = (l*x+n*y+t*z,l*u+n*v+t*w)} = M) ∧
      (∀ x y z u v w : ℝ, (x,u) ∈ S → (y,v) ∈ S → (z,w) ∈ S →
        volume.real {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
          q = (l*x+n*y+t*z,l*u+n*v+t*w)} ≤ M) ∧
      C*δ^p < 1-M/volume.real S ∧
      (∀ r, r ∈ L ↔ 1 ≤ r ∧ ∃ (x y z u v w f g : ℝ) (U : Set (ℝ × ℝ)),
        U = {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
          q = (l*x+n*y+t*z,l*u+n*v+t*w)} ∧
        0 < volume.real U ∧ U ⊆ S ∧ S ⊆ (fun q : ℝ × ℝ => (f+r*q.1,g+r*q.2)) '' U) ∧
      2 ∈ L ∧ C*δ^p < sInf L-1 := by
  obtain ⟨t,b,i₀,i₁,i₂,j,h,a,c,δ,A,M,K,ht,hu,hb,h₀,h₁,h₂,hj,_,ha,hc,
    hm,hx,hy,hK,hpt,hmax,hδ,hpos,hcut,_,_,hfail,hA,_,hM,hMA,
    htop,hdet,_,hgap,hrate,hscale⟩ := hpower p C cap hp hC hcap
  let S := {q : ℝ × ℝ | K q.1 q.2}
  have hb₀ : 0 < b := by linarith only [hu,hb]
  have hb₁ : b ≤ 1 := by linarith only [ht,hb]
  obtain ⟨hs,hv,hi,hvol,hx₁,hy₁,hx₂,hxy,hy₂⟩ :=
    hbody b a c h i₀ i₁ i₂ j K hb₀ hb₁ ha hc h₀ h₁ h₂ hj hm hx hy hK S rfl
  have harea : volume.real S = A := hvol.trans hA.symm
  let L := {r : ℝ | 1 ≤ r ∧ ∃ x y z u v w f g : ℝ,
      (x,u) ∈ S ∧ (y,v) ∈ S ∧ (z,w) ∈ S ∧ 0 < |(y-x)*(w-u)-(z-x)*(v-u)| ∧
      S ⊆ {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        q = (l*(f+r*x)+n*(f+r*y)+t*(f+r*z),l*(g+r*u)+n*(g+r*v)+t*(g+r*w))}}
  obtain ⟨hL,hD⟩ := pentagon_infimum t b a c h M S hb₀ hb₁ ha hc hK hclosed hdet
    (by rw [harea]; exact hscale) L (fun _ => Iff.rfl)
  refine ⟨δ,h,M,S,L,hs,hv,hi,by rw [harea]; exact hM.trans_le hMA,
    hx₁,hy₁,by rw [hvol]; exact hx₂,hxy,by rw [hvol]; exact hy₂,
    hpt,fun q hq => hmax q.1 q.2 hq,hδ,hpos,hcut,hfail,hM,?_,?_,
    by rw [harea]; exact hgap,geometric_radii S hv hclosed L (fun _ => Iff.rfl),
    hL,hrate.trans_le hD⟩
  · obtain ⟨x,y,z,u,v,w,h1,h2,h3,he⟩ := htop
    refine ⟨x,y,z,u,v,w,h1,h2,h3,?_⟩
    have hv' := hclosed x u y v z w
    rw [he,abs_of_nonneg (by positivity)] at hv'
    linarith only [hv']
  · intro x y z u v w h1 h2 h3
    linarith only [hclosed x u y v z w,hdet x y z u v w h1 h2 h3]

/-- Geometric counterexamples to every p > 1/2 at arbitrary deficit
cutoffs. The inputs are the four declarations outer_power,
reference_triangle, rotation_image and rotation_plane. -/
theorem rotation_result
    (hpower : ∀ (p C cap : ℝ) (_hp : 1/2 < p) (_hC : 0 < C) (_hcap : 0 < cap),
    ∃ (t c δ : ℝ) (K : ℝ → ℝ → Prop),
      0 < t ∧ t ≤ 1/4 ∧ c^2+3*t^2 = 1 ∧ t ≤ c ∧
      (∀ x y : ℝ, K x y ↔ ∃ u v : ℝ, -1 ≤ u ∧ u+3*v ≤ 2 ∧ u-3*v ≤ 2 ∧
        x = c*u-3*t*v ∧ y = t*u+c*v) ∧
      K (2*c) (2*t) ∧ (∀ x y, K x y → x ≤ 2*c) ∧
      δ = 2-2*c ∧ 0 < δ ∧ δ ≤ cap ∧ 3*t^2 ≤ δ ∧ δ ≤ 6*t^2 ∧
      C * δ^p < t/3 ∧ ¬ (∀ x y, K x y →
        -(1+C*δ^p) ≤ x ∧ x+3*y ≤ 2*(1+C*δ^p) ∧ x-3*y ≤ 2*(1+C*δ^p)))
    (hbase : ∀ (T : Set (ℝ × ℝ))
    (_hT : T = {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1+3*p.2 ≤ 2 ∧ p.1-3*p.2 ≤ 2}),
    IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧
    volume.real T = 3 ∧
    (∫ p in T, p.1) = 0 ∧ (∫ p in T, p.2) = 0 ∧
    (∫ p in T, p.1^2) = 3/2 ∧ (∫ p in T, p.1*p.2) = 0 ∧
    (∫ p in T, p.2^2) = 3/6)
    (himage : ∀ (t c : ℝ) (K : ℝ → ℝ → Prop)
    (_hK : ∀ x y : ℝ, K x y ↔ ∃ u v : ℝ,
      -1 ≤ u ∧ u+3*v ≤ 2 ∧ u-3*v ≤ 2 ∧ x = c*u-3*t*v ∧ y = t*u+c*v),
    {p : ℝ × ℝ | K p.1 p.2} =
      (fun p : ℝ × ℝ => (c*p.1-3*t*p.2,t*p.1+c*p.2)) ''
        {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1+3*p.2 ≤ 2 ∧ p.1-3*p.2 ≤ 2})
    (hrot : ∀ (t c : ℝ) (_ht : 0 < t) (_he : c^2+3*t^2 = 1)
    (T S : Set (ℝ × ℝ))
    (_hS : S = (fun p : ℝ × ℝ => (c*p.1-3*t*p.2,t*p.1+c*p.2)) '' T)
    (_hc : IsCompact T) (_hv : Convex ℝ T) (_hi : (interior T).Nonempty)
    (_ha : volume.real T = 3)
    (_hx : (∫ p in T, p.1) = 0) (_hy : (∫ p in T, p.2) = 0)
    (_hxx : (∫ p in T, p.1^2) = 3/2) (_hxy : (∫ p in T, p.1*p.2) = 0)
    (_hyy : (∫ p in T, p.2^2) = 3/6),
    IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
    volume.real S = 3 ∧
    (∫ p in S, p.1) = 0 ∧ (∫ p in S, p.2) = 0 ∧
    (∫ p in S, p.1^2) = 3/2 ∧ (∫ p in S, p.1*p.2) = 0 ∧
    (∫ p in S, p.2^2) = 3/6)
    (p C cap : ℝ) (hp : 1/2 < p) (hC : 0 < C) (hcap : 0 < cap) :
    ∃ (δ h : ℝ) (S : Set (ℝ × ℝ)),
      IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ 0 < volume.real S ∧
      (∫ z in S, z.1) = 0 ∧ (∫ z in S, z.2) = 0 ∧
      (∫ z in S, z.1^2) = volume.real S/2 ∧ (∫ z in S, z.1*z.2) = 0 ∧
      (∫ z in S, z.2^2) = volume.real S/6 ∧
      (∃ y : ℝ, (h,y) ∈ S) ∧ (∀ z ∈ S, z.1 ≤ h) ∧ δ = 2-h ∧ 0 < δ ∧ δ ≤ cap ∧
      ¬ (∀ z ∈ S, -(1+C*δ^p) ≤ z.1 ∧
        z.1+3*z.2 ≤ 2*(1+C*δ^p) ∧ z.1-3*z.2 ≤ 2*(1+C*δ^p)) := by
  obtain ⟨t,c,δ,K,ht,_,he,_,hK,hpt,hmax,hδ,hpos,hcut,_,_,_,hfail⟩ :=
    hpower p C cap hp hC hcap
  let T := {q : ℝ × ℝ | -1 ≤ q.1 ∧ q.1+3*q.2 ≤ 2 ∧ q.1-3*q.2 ≤ 2}
  let S := {q : ℝ × ℝ | K q.1 q.2}
  obtain ⟨hc,hv,hi,ha,hx,hy,hxx,hxy,hyy⟩ := hbase T rfl
  obtain ⟨hs,hsv,hsi,hsa,hx₁,hy₁,hx₂,hxy',hy₂⟩ :=
    hrot t c ht he T S (himage t c K hK) hc hv hi ha hx hy hxx hxy hyy
  refine ⟨δ,2*c,S,hs,hsv,hsi,by rw [hsa]; norm_num,hx₁,hy₁,
    by rw [hsa]; exact hx₂,hxy',by rw [hsa]; exact hy₂,
    ⟨2*t,hpt⟩,fun q hq => hmax q.1 q.2 hq,hδ,hpos,hcut,?_⟩
  intro hinc
  exact hfail (fun x y hxy => hinc (x,y) hxy)

end MX0017.Sharp

namespace MX0017.Comparison
open MeasureTheory Set

/-- Minimize a normalized barycentric coordinate. The negative cap contains
the open triangle on the opposite side with apex the minimizing point.
A zero minimum needs no boundary or nondegeneracy argument. -/
theorem cap_area (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (M D : ℝ) (hm : 0 < M) (hd : |D| = 2*M)
    (bound : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| ≤ 2*M)
    (y z : ℝ × ℝ) (hy : y ∈ K) (hz : z ∈ K) :
    let F := fun p : ℝ × ℝ =>
      ((y.1-p.1)*(z.2-p.2)-(z.1-p.1)*(y.2-p.2))/D
    Continuous F ∧ (∀ p ∈ K, F p ≤ 1) ∧
    ∃ a : ℝ, 0 ≤ a ∧ (∀ p ∈ K, -a ≤ F p) ∧
      a*M ≤ volume.real (K ∩ {p | F p < 0}) := by
  intro F
  have cf : Continuous F := by unfold F; fun_prop
  have dp : 0 < |D| := by rw [hd]; exact mul_pos (by norm_num) hm
  refine ⟨cf,?_,?_⟩
  · intro p hp
    refine (le_abs_self _).trans ?_
    unfold F
    rw [abs_div]
    exact (div_le_iff₀ dp).mpr (by rw [one_mul,hd]; exact bound p hp y hy z hz)
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn ⟨y,hy⟩ cf.continuousOn
  have hw0 : F w ≤ 0 := by
    have hy0 : F y = 0 := by simp [F]
    exact (hmin hy).trans hy0.le
  refine ⟨-F w,neg_nonneg.mpr hw0,fun p hp => by rw [neg_neg]; exact hmin hp,?_⟩
  rcases hw0.eq_or_lt with eq | neg
  · rw [eq,neg_zero,zero_mul]
    exact measureReal_nonneg
  let S := {p : ℝ × ℝ | ∃ l n t : ℝ, 0 < l ∧ 0 < n ∧ 0 < t ∧ l+n+t = 1 ∧
    p = (l*w.1+n*y.1+t*z.1,l*w.2+n*y.2+t*z.2)}
  have sub : S ⊆ K ∩ {p | F p < 0} := by
    rintro p ⟨l,n,t,hl,hn,ht,he,rfl⟩
    refine ⟨Determinant.positiveWeights K hv _ _ _ _ _ _ l n t hw hy hz hl hn ht he,?_⟩
    have eq : F (l*w.1+n*y.1+t*z.1,l*w.2+n*y.2+t*z.2) = l*F w := by
      rw [show t = 1-l-n by linarith only [he]]
      dsimp only [F]
      ring
    exact eq.trans_lt (mul_neg_of_pos_of_neg hl neg)
  have mono := measureReal_mono (μ := volume) sub
    ((measure_mono inter_subset_left).trans_lt hc.measure_lt_top).ne
  have area := Determinant.barycentricArea w.1 w.2 y.1 y.2 z.1 z.2
  change 2*volume.real S = _ at area
  have eq : |F w| * |D| = 2*volume.real S := by
    unfold F
    rw [abs_div,div_mul_cancel₀ _ dp.ne',area]
  rw [abs_of_neg neg,hd] at eq
  linarith only [eq,mono]

/-- Allocate the three open caps separately. No two barycentric coordinates
can be negative if all three are bounded above by one. -/
theorem pack (K U : Set (ℝ × ℝ)) (hc : IsCompact K) (hu : U ⊆ K)
    (A B C : ℝ × ℝ → ℝ) (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (ha : ∀ p ∈ K, A p ≤ 1) (hb : ∀ p ∈ K, B p ≤ 1) (hd : ∀ p ∈ K, C p ≤ 1)
    (sum : ∀ p, A p + B p + C p = 1)
    (pos : ∀ p ∈ U, 0 ≤ A p ∧ 0 ≤ B p ∧ 0 ≤ C p) :
    volume.real U + volume.real (K ∩ {p | A p < 0}) +
    volume.real (K ∩ {p | B p < 0}) + volume.real (K ∩ {p | C p < 0}) ≤ volume.real K := by
  let X := K ∩ {p | A p < 0}
  let Y := K ∩ {p | B p < 0}
  let Z := K ∩ {p | C p < 0}
  have dx : Disjoint U X := Set.disjoint_left.mpr fun p hp hx => (pos p hp).1.not_gt hx.2
  have dy : Disjoint (U ∪ X) Y := by
    apply Set.disjoint_left.mpr
    rintro p (u|⟨_,x⟩) ⟨k,y⟩
    · exact (pos p u).2.1.not_gt y
    · change A p < 0 at x
      change B p < 0 at y
      linarith only [sum p,hd p k,x,y]
  have dz : Disjoint (U ∪ X ∪ Y) Z := by
    apply Set.disjoint_left.mpr
    rintro p ((u|⟨_,x⟩)|⟨_,y⟩) ⟨k,z⟩
    · exact (pos p u).2.2.not_gt z
    · change A p < 0 at x
      change C p < 0 at z
      linarith only [sum p,hb p k,x,z]
    · change B p < 0 at y
      change C p < 0 at z
      linarith only [sum p,ha p k,y,z]
  have mx : MeasurableSet X := hc.measurableSet.inter (isOpen_lt ca continuous_const).measurableSet
  have my : MeasurableSet Y := hc.measurableSet.inter (isOpen_lt cb continuous_const).measurableSet
  have mz : MeasurableSet Z := hc.measurableSet.inter (isOpen_lt cc continuous_const).measurableSet
  have fin (S : Set (ℝ × ℝ)) (s : S ⊆ K) : volume S ≠ ⊤ :=
    ((measure_mono s).trans_lt hc.measure_lt_top).ne
  have sx : U ∪ X ⊆ K := union_subset hu inter_subset_left
  have sy : U ∪ X ∪ Y ⊆ K := union_subset sx inter_subset_left
  have sz : U ∪ X ∪ Y ∪ Z ⊆ K := union_subset sy inter_subset_left
  have h := measureReal_mono (μ := volume) sz hc.measure_lt_top.ne
  rw [measureReal_union dz mz (fin _ sy) (fin _ inter_subset_left),
      measureReal_union dy my (fin _ sx) (fin _ inter_subset_left),
      measureReal_union dx mx (fin _ hu) (fin _ inter_subset_left)] at h
  exact h

/-- The coefficient shift is a single translation of a positive homothet. -/
theorem cover (K : Set (ℝ × ℝ)) (x y z : ℝ × ℝ)
    (A B C : ℝ × ℝ → ℝ) (a b c : ℝ)
    (ha : ∀ p ∈ K, -a ≤ A p) (hb : ∀ p ∈ K, -b ≤ B p) (hc : ∀ p ∈ K, -c ≤ C p)
    (sum : ∀ p, A p + B p + C p = 1)
    (fst : ∀ p, A p*x.1+B p*y.1+C p*z.1 = p.1)
    (snd : ∀ p, A p*x.2+B p*y.2+C p*z.2 = p.2)
    (r : ℝ) (hr : r = 1+a+b+c) (hp : 0 < r) :
    ∃ f g : ℝ, K ⊆ (fun q : ℝ × ℝ => (f+r*q.1,g+r*q.2)) ''
      {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        q = (l*x.1+n*y.1+t*z.1,l*x.2+n*y.2+t*z.2)} := by
  refine ⟨-(a*x.1+b*y.1+c*z.1),-(a*x.2+b*y.2+c*z.2),?_⟩
  intro p pk
  let l := (A p+a)/r
  let n := (B p+b)/r
  let t := (C p+c)/r
  have hsum : l+n+t=1 := by
    unfold l n t
    rw [← add_div,← add_div,div_eq_iff hp.ne']
    linarith only [sum p,hr]
  refine ⟨_,⟨l,n,t,div_nonneg (by linarith only [ha p pk]) hp.le,
    div_nonneg (by linarith only [hb p pk]) hp.le,
    div_nonneg (by linarith only [hc p pk]) hp.le,hsum,rfl⟩,?_⟩
  have scale (u v w : ℝ) :
      -(a*u+b*v+c*w)+r*(l*u+n*v+t*w) = A p*u+B p*v+C p*w := by
    unfold l n t
    field_simp
    ring
  exact Prod.ext ((scale x.1 y.1 z.1).trans (fst p)) ((scale x.2 y.2 z.2).trans (snd p))

/-- Area comparison for any compact convex planar body with a positive
maximum inscribed area. The radii allow arbitrary translations. -/
theorem area_distance (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (M : ℝ) (hm : 0 < M)
    (greatest : IsGreatest {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)|} M) :
    let L := {r : ℝ | 1 ≤ r ∧ ∃ (x y z u v w f g : ℝ) (U : Set (ℝ × ℝ)),
      U = {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        q = (l*x+n*y+t*z,l*u+n*v+t*w)} ∧
      0 < volume.real U ∧ U ⊆ K ∧ K ⊆ (fun q : ℝ × ℝ => (f+r*q.1,g+r*q.2)) '' U}
    L.Nonempty ∧ Real.sqrt (volume.real K/M) ≤ sInf L ∧ sInf L ≤ volume.real K/M := by
  intro L
  have bound : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| ≤ 2*M := by
    intro x hx y hy z hz
    let V := |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)|
    have h : V/2 ≤ M := greatest.2 ⟨x,hx,y,hy,z,hz,by change 2*(V/2)=V; ring⟩
    change V ≤ 2*M
    linarith only [h]
  obtain ⟨x,hx,y,hy,z,hz,area⟩ := greatest.1
  let D := (y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)
  have hd : |D| = 2*M := area.symm
  have dn : D ≠ 0 := abs_pos.mp (hd.symm ▸ mul_pos (by norm_num) hm : 0 < |D|)
  let U := {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t=1 ∧
    q = (l*x.1+n*y.1+t*z.1,l*x.2+n*y.2+t*z.2)}
  have hu : U ⊆ K := (Sharp.inscribed_iff K hv _ _ _ _ _ _).mpr ⟨hx,hy,hz⟩
  have vol : volume.real U = M := by
    have eq := Determinant.barycentricAreaClosed x.1 x.2 y.1 y.2 z.1 z.2
    change 2*volume.real U = |D| at eq
    linarith only [eq,hd]
  let A := fun p : ℝ × ℝ => ((y.1-p.1)*(z.2-p.2)-(z.1-p.1)*(y.2-p.2))/D
  let B := fun p : ℝ × ℝ => ((z.1-p.1)*(x.2-p.2)-(x.1-p.1)*(z.2-p.2))/D
  let C := fun p : ℝ × ℝ => ((x.1-p.1)*(y.2-p.2)-(y.1-p.1)*(x.2-p.2))/D
  obtain ⟨ca,ma,a,pa,ha,va⟩ := cap_area K hc hv M D hm hd bound y z hy hz
  obtain ⟨cb,mb,b,pb,hb,vb⟩ := cap_area K hc hv M D hm hd bound z x hz hx
  obtain ⟨cc,mc,c,pc,hc',vc⟩ := cap_area K hc hv M D hm hd bound x y hx hy
  have sum (p) : A p+B p+C p = 1 := by
    dsimp only [A,B,C]
    field_simp
    unfold D
    ring
  have fst (p) : A p*x.1+B p*y.1+C p*z.1 = p.1 := by
    dsimp only [A,B,C]
    field_simp
    unfold D
    ring
  have snd (p) : A p*x.2+B p*y.2+C p*z.2 = p.2 := by
    dsimp only [A,B,C]
    field_simp
    unfold D
    ring
  have pos : ∀ p ∈ U, 0 ≤ A p ∧ 0 ≤ B p ∧ 0 ≤ C p := by
    rintro p ⟨l,n,t,hl,hn,ht,h,rfl⟩
    refine ⟨hl.trans_eq ?_,hn.trans_eq ?_,ht.trans_eq ?_⟩ <;>
      dsimp only [A,B,C] <;> symm <;> apply (div_eq_iff dn).mpr <;>
      rw [show t = 1-l-n by linarith only [h]] <;> unfold D <;> ring
  have cap := pack K U hc hu A B C ca cb cc ma mb mc sum pos
  rw [vol] at cap
  let r := 1+a+b+c
  have hr : 1 ≤ r := by unfold r; linarith only [pa,pb,pc]
  have cost : r ≤ volume.real K/M := by
    apply (le_div_iff₀ hm).mpr
    unfold r
    linarith only [cap,va,vb,vc]
  obtain ⟨f,g,out⟩ := cover K x y z A B C a b c ha hb hc' sum fst snd r rfl (zero_lt_one.trans_le hr)
  have mem : r ∈ L :=
    ⟨hr,x.1,y.1,z.1,x.2,y.2,z.2,f,g,U,rfl,vol.symm ▸ hm,hu,out⟩
  have ne : L.Nonempty := ⟨r,mem⟩
  have low : BddBelow L := ⟨1,fun _ h => h.1⟩
  refine ⟨ne,le_csInf ne ?_,(csInf_le low mem).trans cost⟩
  rintro s ⟨hs,i,j,k,u,v,w,F,G,_,rfl,_,inside,outside⟩
  obtain ⟨hi,hj,hk⟩ := (Sharp.inscribed_iff K hv i j k u v w).mp inside
  rw [Sharp.translated_triangle] at outside
  have bound' : ∀ i j k u v w : ℝ, (i,u) ∈ K → (j,v) ∈ K → (k,w) ∈ K →
        |(j-i)*(w-u)-(k-i)*(v-u)| ≤ 2*M :=
    fun i j k u v w a b c => bound (i,u) a (j,v) b (k,w) c
  have cmp := Sharp.covering_area K M Determinant.barycentricAreaClosed bound' s
    i j k u v w F G hi hj hk outside
  exact (Real.sqrt_le_left (zero_le_one.trans hs)).mpr ((div_le_iff₀ hm).mpr cmp)

end MX0017.Comparison


open Set MeasureTheory

namespace MX0017.Body

theorem positive (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hi : (interior K).Nonempty) :
    0 < volume.real K := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne'
    hc.measure_ne_top

/-- Cartesian coordinates of the closed convex hull, also for collinear triples. -/
theorem triangle (x y z : ℝ × ℝ) :
    convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) =
      {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t=1 ∧
        p = (l*x.1+n*y.1+t*z.1, l*x.2+n*y.2+t*z.2)} := by
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by norm_num,by simp⟩
      · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,by norm_num,by simp⟩
      · exact ⟨0,0,1,le_rfl,le_rfl,by norm_num,by norm_num,by simp⟩
    · rintro _ ⟨a,b,c,ha,hb,hc,habc,rfl⟩ _ ⟨d,e,f,hd,he,hf,hdef,rfl⟩ u v hu hv huv
      refine ⟨u*a+v*d,u*b+v*e,u*c+v*f,by positivity,by positivity,by positivity,?_,?_⟩
      · linarith only [congrArg (fun q : ℝ => u*q) habc,congrArg (fun q : ℝ => v*q) hdef,huv]
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
  · rintro _ ⟨a,b,c,ha,hb,hc,hs,rfl⟩
    have hx := subset_convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) (show x ∈ ({x,y,z} : Set _) by simp)
    have hy := subset_convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) (show y ∈ ({x,y,z} : Set _) by simp)
    have hz := subset_convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) (show z ∈ ({x,y,z} : Set _) by simp)
    have hv := convex_convexHull ℝ ({x,y,z} : Set (ℝ × ℝ))
    rcases (add_nonneg ha hb).eq_or_lt with h|h
    · have ha' : a = 0 := by linarith
      have hb' : b = 0 := by linarith
      have hc' : c = 1 := by linarith
      simpa [ha',hb',hc'] using hz
    have hab := hv hx hy (div_nonneg ha h.le) (div_nonneg hb h.le)
      (show a/(a+b)+b/(a+b)=1 by rw [← add_div,div_self h.ne'])
    have h' := hv hab hz h.le hc hs
    have e : (a+b) • ((a/(a+b)) • x + (b/(a+b)) • y) + c • z =
        (a*x.1+b*y.1+c*z.1,a*x.2+b*y.2+c*z.2) := by
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
      rfl
    rwa [e] at h'

/-- A unit normal has exactly the two possible perpendicular unit vectors. -/
theorem perpendicular (a b c d : ℝ) (hu : a^2+b^2=1)
    (hv : c^2+d^2=1) (ho : a*c+b*d=0) :
    (c=b ∧ d= -a) ∨ (c= -b ∧ d=a) := by
  have eq : (a*d-b*c)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring
  rw [hu,hv,ho] at eq
  have h : (a*d-b*c-1)*(a*d-b*c+1)=0 := by linarith only [eq]
  have e : a*(a*c+b*d)-b*(a*d-b*c)=c := by
    linarith only [congrArg (fun t : ℝ => t*c) hu]
  have f : b*(a*c+b*d)+a*(a*d-b*c)=d := by
    linarith only [congrArg (fun t : ℝ => t*d) hu]
  rcases mul_eq_zero.mp h with h|h
  · have hh : a*d-b*c=1 := sub_eq_zero.mp h
    rw [ho,hh] at e f
    right
    constructor <;> linarith only [e,f]
  · have hh : a*d-b*c= -1 := by linarith only [h]
    rw [ho,hh] at e f
    left
    constructor <;> linarith only [e,f]

/-- Scaling the triangle is independent of the choice of perpendicular. -/
theorem prescribed (a b c d R k : ℝ) (hu : a^2+b^2=1)
    (hv : c^2+d^2=1) (ho : a*c+b*d=0) :
    (fun p : ℝ × ℝ => R • p) ''
      convexHull ℝ ({(2*a,2*b),(-a+k*c,-b+k*d),(-a-k*c,-b-k*d)} : Set (ℝ × ℝ)) =
      {p : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t=1 ∧
       p = (R*(l*(2*a)+n*(-a+k*b)+t*(-a-k*b)),R*(l*(2*b)+n*(-b-k*a)+t*(-b+k*a)))} := by
  have h : ({(2*a,2*b),(-a+k*c,-b+k*d),(-a-k*c,-b-k*d)} : Set (ℝ × ℝ)) =
      {(2*a,2*b),(-a+k*b,-b-k*a),(-a-k*b,-b+k*a)} := by
    rcases perpendicular a b c d hu hv ho with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
      simp [sub_eq_add_neg]
    · rw [h₁,h₂]
      ext p
      simp only [mem_insert_iff,mem_singleton_iff,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
      exact or_congr Iff.rfl or_comm
  rw [h,triangle]
  ext p
  constructor
  · rintro ⟨_,⟨l,n,t,hl,hn,ht,hs,rfl⟩,rfl⟩
    exact ⟨l,n,t,hl,hn,ht,hs,rfl⟩
  · rintro ⟨l,n,t,hl,hn,ht,hs,rfl⟩
    exact ⟨_,⟨l,n,t,hl,hn,ht,hs,rfl⟩,rfl⟩


/-- The feasible radii are precisely those of a positive-area convex hull
of three vertices, allowing an arbitrary translation. -/
theorem radii (K : Set (ℝ × ℝ)) :
    {r : ℝ | 1 ≤ r ∧ ∃ (x y z v : ℝ × ℝ) (S : Set (ℝ × ℝ)),
      S = convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) ∧
      0 < volume.real S ∧ S ⊆ K ∧ K ⊆ (fun q : ℝ × ℝ => v + r • q) '' S} =
    {r : ℝ | 1 ≤ r ∧ ∃ (x y z u v w f g : ℝ) (U : Set (ℝ × ℝ)),
      U = {q : ℝ × ℝ | ∃ l n t : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ t ∧ l+n+t = 1 ∧
        q = (l*x+n*y+t*z,l*u+n*v+t*w)} ∧
      0 < volume.real U ∧ U ⊆ K ∧ K ⊆ (fun q : ℝ × ℝ => (f+r*q.1,g+r*q.2)) '' U} := by
  ext r
  constructor
  · rintro ⟨hr,x,y,z,v,U,e,hA,hU,hK⟩
    rw [triangle] at e
    exact ⟨hr,x.1,y.1,z.1,x.2,y.2,z.2,v.1,v.2,U,e,hA,hU,hK⟩
  · rintro ⟨hr,x,y,z,u,v,w,f,g,U,e,hA,hU,hK⟩
    refine ⟨hr,(x,u),(y,v),(z,w),(f,g),U,?_,hA,hU,hK⟩
    rw [triangle]
    exact e

/-- A body with interior contains a triple with nonzero signed doubled area. -/
theorem nondegenerate (K : Set (ℝ × ℝ)) (hi : (interior K).Nonempty) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
      0 < |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| := by
  obtain ⟨⟨a,b⟩,hp⟩ := hi
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hr' : r/2 < r := by linarith
  have h0 : 0 < r/2 := by linarith
  have hy : (a+r/2,b) ∈ K := by
    apply h
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero,abs_of_pos h0]
    exact max_lt hr' hr
  have hz : (a,b+r/2) ∈ K := by
    apply h
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero,abs_of_pos h0]
    exact max_lt hr hr'
  refine ⟨(a,b),interior_subset hp,(a+r/2,b),hy,(a,b+r/2),hz,?_⟩
  simp only [add_sub_cancel_left,sub_self,zero_mul,sub_zero]
  exact abs_pos.mpr (mul_pos h0 h0).ne'

end MX0017.Body

namespace MX0017.Body

/-- For a compact convex body, positive area, attainment and maximality
are all expressed with Lebesgue area on actual closed convex hulls. -/
theorem attained (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (M : ℝ)
    (hm : IsGreatest {m : ℝ | ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K,
       2*m = |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)|} M) :
    0 < M ∧ M ≤ volume.real K ∧
      IsGreatest {m : ℝ | ∃ x y z : ℝ × ℝ,
        convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) ⊆ K ∧
        m = volume.real (convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)))} M := by
  have area (x y z : ℝ × ℝ) :
      2*volume.real (convexHull ℝ ({x,y,z} : Set (ℝ × ℝ))) =
      |(y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)| := by
    rw [triangle]
    exact Determinant.barycentricAreaClosed x.1 x.2 y.1 y.2 z.1 z.2
  obtain ⟨p,hp,q,hq,r,hr,hpos⟩ := nondegenerate K hi
  have pos : 0 < M := by
    refine lt_of_lt_of_le (div_pos hpos (show (0:ℝ) < 2 by norm_num)) ?_
    exact hm.2 ⟨p,hp,q,hq,r,hr,by ring⟩
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := hm.1
  have sub : convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) ⊆ K :=
    hv.convexHull_subset_iff.mpr (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)))
  have hm' : M = volume.real (convexHull ℝ ({x,y,z} : Set (ℝ × ℝ))) := by
    linarith only [he,area x y z]
  refine ⟨pos,hm'.le.trans (measureReal_mono sub hc.measure_ne_top),⟨x,y,z,sub,hm'⟩,?_⟩
  rintro _ ⟨u,v,w,hsub,rfl⟩
  have he' := hv.convexHull_subset_iff.mp hsub
  exact hm.2 ⟨u,he' (by simp),v,he' (by simp),w,he' (by simp),area u v w⟩

end MX0017.Body

namespace MX0017.Paper

/-- Free triangle proposition on the original plane. The inscribed
triangle giving the maximum has positive area and the infimum ranges over
all translations of all admissible triangles. -/
theorem free (K : Set (ℝ × ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty)
    (m₁ : ∀ u v : ℝ, (∫ z in K, u*z.1+v*z.2) = 0)
    (m₂ : ∀ u v : ℝ, (∫ z in K, (u*z.1+v*z.2)^2) = volume.real K*((u^2+v^2)/2))
    (a b : ℝ) (hu : a^2+b^2=1) (δ : ℝ)
    (he : δ = 2-sSup ((fun z : ℝ × ℝ => a*z.1+b*z.2) '' K))
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/1000) :
    let L := {r : ℝ | 1 ≤ r ∧ ∃ (x y z v : ℝ × ℝ) (S : Set (ℝ × ℝ)),
      S = convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) ∧
      0 < volume.real S ∧ S ⊆ K ∧ K ⊆ (fun q : ℝ × ℝ => v + r • q) '' S}
    ∃ M : ℝ, 0 < M ∧ IsGreatest {m : ℝ | ∃ x y z : ℝ × ℝ,
        convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)) ⊆ K ∧
        m = volume.real (convexHull ℝ ({x,y,z} : Set (ℝ × ℝ)))} M ∧
      let g := 1-M/volume.real K
      0 ≤ g ∧ g < 1 ∧ g ≤ Real.sqrt δ/(3-δ)+(12*δ/(3-δ)^2)^(1/3:ℝ) ∧
      L.Nonempty ∧ (1-g)^(-(1/2):ℝ) ≤ sInf L ∧ sInf L ≤ (1-g)⁻¹ := by
  intro L
  have hA := Body.positive K hc hi
  obtain ⟨M,hm,hg⟩ := Free.areaLossPhysical K hc hv hA m₁ m₂ a b hu δ he hδ hsmall
  obtain ⟨hp,hmax,hm'⟩ := Body.attained K hc hv hi M hm
  obtain ⟨hl,hd,hd'⟩ := Comparison.area_distance K hc hv M hp hm
  have hn : L.Nonempty ∧ Real.sqrt (volume.real K/M) ≤ sInf L ∧ sInf L ≤ volume.real K/M := by
    unfold L
    rw [Body.radii]
    exact ⟨hl,hd,hd'⟩
  refine ⟨M,hp,hm',?_⟩
  intro g
  have g₀ : 0 ≤ g := sub_nonneg.mpr ((div_le_one hA).mpr hmax)
  have g₁ : g < 1 := sub_lt_self 1 (div_pos hp hA)
  have e : 1-g = M/volume.real K := by unfold g;ring
  rw [Real.sqrt_eq_rpow] at hn
  refine ⟨g₀,g₁,?_,hn.1,?_,?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact hg
  · rw [Real.rpow_neg_eq_inv_rpow,e,inv_div]
    exact hn.2.1
  · rw [e,inv_div]
    exact hn.2.2

end MX0017.Paper

