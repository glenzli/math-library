# 张量代数的高阶正规化 Hochschild 同调消失

来源：《同调代数》第 26 章 [第 26.2 节](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md)，推论 26.2 的高阶消失断言（固定修订 249ad7078c02f10018d18a209937d21e722cb67f，39–42 行）。与历史审校结果 laplace-audit-s4-homological-ch25-36-20261227（结果树 073b282e641563457cc9cb02eb5a400fa84bf726）相同，章哈希 d38f6030ca16d02a790f306db1d75e8fac2498c36fd4a26a8f035eeb3823ffbc。

[Lean 源码](TensorAlgebraHochschildHigher.lean) · [局部来源索引](TensorAlgebraHochschildHigher_SOURCE_INDEX.jsonl)

## 真正的逐字母收缩和正规化张量链

- 在正规化 word-bar 中，外词可为空、内部词按类型非空，次数恰为内部词个数。boundary_alternating_faces 验证每一次微分为先合并外词及第一个词、再依次合并内部词、末项绕回外词的交替和；boundary_squared 在整个字词复形证明二次微分为零。对第一内部词逐字母拆分，尾部空词不贡献额外项。high_contraction_symbol 严格证明次数至少二的每个基向量满足收缩恒等式 d h+h d=id；high_contraction、high_word_cycles_are_boundaries 将它线性扩展到相应次数全部链，构造每个循环的具体边界原像。
- 真实代数商 A/k1 的非空词基 reduced_word_basis_class 由互逆线性映射构造。实际左结合迭代正规化张量链按 C₀=A、Cₙ₊₁=Cₙ⊗(A/k1) 递归构造，bar_tensor_equiv 给每次数的线性同构，bar_tensor_basis_zero、bar_tensor_basis_succ 逐项验证所有字词基与真实纯张量对应，不将“像 bar 的复形”直接假设为真实 bar。tensor_bar_boundary_faces 验证实际张量微分在完整基上的全部交替面；对实际 TensorAlgebra，先前发布的 tensor_word_basis_mul 保证字词拼接正是代数乘法。另以所有一次、二次纯词基的精确坐标公式 tensor_bar_boundary_one_word 和 tensor_bar_boundary_two_word 核对已发表的真实正规化低阶边界。依赖 [HH0](TensorAlgebraHochschildZero_SOURCE_MAP.md)（9d25a70dae453d22eb61256702227f264994e9b6）和 [HH1](TensorAlgebraHochschildOne_SOURCE_MAP.md)（757b946c7da2a5a39cd52d1be5bf0136ca08bd32），无旧模块或共享入口修改。
- tensor_bar_boundary_squared、tensor_bar_higher_exact 和 tensor_algebra_higher_hh_vanishes 从收缩证明实际正规化张量链在每一个次数 i≥2 处像等于核，适用于任意域和任意选定基（含原文有限维任意特征的情形），无需把小复形的次数范围作为前提。因此正规化 bar 定义下的高阶同调全部消失，与原文结论一致，但使用独立直接链同伦证明。
- 本条只对应同一推论的高阶消失 proof_obligation，不重复计算独立教材定理数。前三项已发布的 HH₀、HH₁ 部分加上本次给出正规化 bar 意义下该推论全部同调次数的数学断言；**仍未一般形式化非交换包络代数 Tor 与正规化 bar 的比较**，没有把这项比较视作已证，也不修改旧 partial 记录或声称原文26.3完整链比较。源章没有稳定 h-* 锚，使用已接受固定修订字节定位。所有复核证据仅依赖允许的 propext、Classical.choice、Quot.sound。
