# 张量代数正规化 Hochschild 一次同调

来源：《同调代数》第 26 章 [切口合上以后，边界只旋转一个字母](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md)，推论 26.2 之 HH₁ 断言（固定修订 249ad7078c02f10018d18a209937d21e722cb67f，40–44 行）。该章与历史审校结果 laplace-audit-s4-homological-ch25-36-20261227（树 073b282e641563457cc9cb02eb5a400fa84bf726）字节一致；章哈希 d38f6030ca16d02a790f306db1d75e8fac2498c36fd4a26a8f035eeb3823ffbc。依赖 [TensorAlgebraHochschildZero](TensorAlgebraHochschildZero_SOURCE_MAP.md)，发布修订 9d25a70dae453d22eb61256702227f264994e9b6；未修改已经发布的 Lean 源或索引。

[Lean 源码](TensorAlgebraHochschildOne.lean) · [局部来源索引](TensorAlgebraHochschildOne_SOURCE_INDEX.jsonl)

## 真实链群与同调、轨道基

1. **二边界和循环空间。** 实际正规化 C₂=A⊗(A/k1)⊗(A/k1)，边界 b₂(a[c|d])=ac[d]−a[cd]+da[c]。通过逐个常数商下降完整构造线性映射，证明纯张量公式和 b₁b₂=0。将 HH₁ 表示为在一次链模二边界之后的诱导边界之核。canonical cycle_class_one 的满射、核恰为二边界限制到循环空间分别由 cycle_class_one_surjective、cycle_class_one_kernel 证明，复用 Mathlib 第一同构定理 LinearMap.quotKerEquivOfSurjective 得通常的循环模边界；未再包装一个具体商模 LinearEquiv。
2. **逐字母降复杂度。** marks(l,w) 实际逐字母选择标记，尾词移到左端；marks_append 证明闭合后的 Leibniz 公式，mark_boundary_compress 证明链边界相容；compress_annihilates_boundaries 和 section_compress_quotient 从具体正规化二链关系、归纳证明压缩与单字母截面在边界商上互逆，而不是假定小复形有正确同调。tensor_hh1_mark_equiv 得真正的正规化 bar 一次同调等于差分核。
3. **轨道求和与任意特征。** 使用实际词基的标记字母重索引，证明两相邻旋转的差分为零恰当且仅当标记链的系数沿整个旋转轨道常值。每个旋转轨道纤维有限（Mathlib List.cyclicPermutations），轨道系数和标记链系数互逆，且不需要轨道大小可逆。tensor_hh1_orbit_equiv 是正长度循环轨道的有限支撑空间的真实线性同构；tensor_hh1_degree_basis 给每长度 m 子空间的轨道基，tensor_hh1_degree_basis_coeff 验证每个基向量在同一轨道不同词处的系数恰为 1，其他词为 0。该长度子空间先由实际标记坐标支撑定义，再证明其对应轨道长度条件。tensor_hh1_degree_zero 证长度零子空间为底。
4. **准确覆盖。** 这是原推论 26.2 的 HH₁ 和其长度零子结论的完整补证；先前发布的 HH₀ 部分不重复。原推论整体仍为 partial：未证明 HHᵢ(i≥2) 消失及非交换包络代数 Tor 与正规化 bar 的一般比较，也未证明 26.3 完整双模链比较。明确记录为同一推论的 proof_obligation，不重复增加独立教材定理数。源章没有稳定 h-* 锚，使用固定字节区间。所有复核声明仅依赖允许的 propext、Classical.choice、Quot.sound。
