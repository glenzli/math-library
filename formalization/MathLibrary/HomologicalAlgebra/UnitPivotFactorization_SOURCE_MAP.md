# Removing a unit pivot in a matrix factorization

- Exact source: [books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md:69–73](../../../books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md#L69-L73), SHA256 `8e8fca4c2d968043619171f7124cd0a997108fe25f5f1f0923997a99aafb75cd`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:591–595](../../../books/homological-algebra/SOLUTIONS.md#L591-L595), SHA256 `0ede19bbee47b4e50b4db721f115f6f919ffd44cfdb78ebf2a6d92b3cc631ca7`.
- Fixed Git revision: `a048ed04dad3b3b37b8759a0cd839fa952233ef3`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Exact definition-context hashes: books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md:7–15: `968a3b1fe4ef132da42c6951daaad4e84bf11494d607e47f77b92447547200f2`. No held general theorem or changed example is used as a premise.
- No project dependencies; pinned Mathlib only.

## Mathematical scope

原题69–73、配对答案591–595及实际矩阵分解定义/两侧乘积约定7–15在固定Git base、独审R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前Git与工作树逐字一致；不使用 held 一般周期分解定理或差异例题。对任意交换环S（故尤其局部环），任意有限行列矩阵A,B及单位枢轴A(p₀,p₁)=u，pivotIndex/movedA 给出真正的索引基重排，moved_products 保持原AB=fI与BA=fI。leftChange/leftInverse、rightChange/rightInverse 是明示单位缩放、消去矩阵且左右逆实际成立，normalize 证A真分解为1⊕Schur补A′；ldu 直接复用Mathlib fromBlocks_eq_of_invertible₁₁。companionChange 按反向基变换改写B，transformed_left/right 验两侧原等式保持；companion_blocks 从实际两侧等式投影到三个真实块强制B=fI₁⊕B′，remaining_factorization 验剩余两侧乘积。normalize_any_pivot 将这些全部连接至任意原始位置的实际单位枢轴，不以已归一化为假设。reduce 是真正理想商 S/(f) 的逐条目映射，reduce_mul/one/scalar_identity/fromBlocks 证其保持乘法与对角分解；reduced_normal_form_any 证明归一化过的约化A、B分别为1⊕Ā′和0⊕B̄′，余下两侧乘积确为零，不额外假设。实际 Coker 定义为矩阵线性映射的余域除以像；cokerChange 复用Mathlib toLin′OfInv 与 Submodule.Quotient.equiv 证明双侧基变换的真余核同构，cokerReindex 运输原始基重排，restQuot_ker/surj 证删去单位块的真实余核等价；originalReducedCokerEquiv 给出原始未归一化矩阵模f后的实际余核到剩余块的R线性同构。block_homotopy_equations、reduced_companion_ignores_unit 证明实际单位分量投影、与另一微分的消失；unitComplex 构造真正全次数无限周期链复形，unitD 在奇到偶为恒等、偶到奇为零，unitContraction 是实际 Mathlib Homotopy 从恒等链映射到零，全部次数逐式验证，故保留下来的单位子复形在同伦意义可删且对余核无贡献。完整覆盖原题答，未主张或重证一般矩阵分解自由分解定理；不依赖更强非零因子/局部性条件，所需仅单位枢轴及两侧矩阵分解定义。

## Verification

61 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
