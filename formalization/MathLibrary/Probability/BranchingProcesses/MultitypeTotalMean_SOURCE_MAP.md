# 多型分支过程：真实代人数期望矩阵与整树按型总人数

对象：[第五章推论 5.4](../../../../books/branching-processes/05_multitype_extinction_and_mean_matrix.md)。
教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；全章 SHA-256 `0e31f6d045ac4b24278befba4c801121d77d70b8e000371636cdb2151f149fdd`，与独立审查结果 `review-s3-branching-processes-01-12-result` 的树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 及当前章节字节相同。索引记录原版本、精确行范围及哈希；以章 ID、对象编号定位，未声称存在未经验证的 Math Workspace 锚点。

## 推论 5.4：proved

- `measurable_typed_generation_count` 证明各型真实代人数随机量可测。使用已证原始独立有型顶点坐标模型，完整亲本子代计数向量具有该型联合律，同一父顶点各分量无额外独立假设。
- `typed_child_restricted_lintegral` 证明实际根向量等于 k 的事件与真实单个有型子树可测非负观测量的受限积分因子化。利用此前已经验证的根和整子树独立块、正确型别完整概率律，而非假设条件期望公式。
- `typed_generation_mean_extended_succ` 对固定根向量的有限型子树和取积分，再对所有可数的根向量不交事件求和，得到实际扩展期望矩阵 A_(n+1)=M_ext A_n。`typed_generation_mean_extended_zero` 初值为单位阵，`typed_generation_mean_extended_eq_pow` 得 A_n=M_ext^n（允许无穷）。
- `typed_generation_mean_extended_ne_top` 在有限子代均值条件下先证明每格期望有限；`typed_generation_mean_eq_integral`、`typed_generation_mean_eq_pow` 转成通常实数积分并证明真实代人数均值矩阵为 M^n。从一位 i 型祖先出发，E_i Z_n 正是该矩阵第 i 行，即 e_iᵀM^n。未声称证明了另一个关于 Z_n 的条件期望式。
- `typed_total_count` 定义整个实际家系各型总人数为非负代计数级数，包含祖先。其可测性和 `typed_total_mean_extended_eq_tsum` 的 Tonelli 等式在未假定总期望有限时即成立。
- `typed_mean_pow_perron_bound` 复用前批已证真实谱半径正 Perron 方向（包括单类型全零矩阵边界），由 M^n v=ρ^n v、所有矩阵幂逐格非负得 0≤(M^n)_ij≤ρ^n v_i/v_j。
- `typed_subcritical_mean_powers_summable` 通过 0≤ρ<1 的真实几何上界证明各格、进而整个矩阵幂级数可和。 `typed_mean_geometric_resolvent` 用一般拓扑环中可和幂级数左右逆恒等式、真实行列式可逆及矩阵逆定理，得到 ΣM^n=(I−M)⁻¹，而不是把 I−M 可逆当成额外假设。
- `typed_subcritical_total_mean_finite` 证明实际扩展总期望有限；`typed_subcritical_total_mean_resolvent` 先由此推实际总人数几乎必然有限，随后作通常实数期望转换、将 Tonelli 与矩阵逆等式组合，得到每一祖先类型 i、计数类型 j 的总人数真实期望等于 ((I−M)⁻¹)_ij。按 i 固定即教材所述期待行向量。

这完整覆盖推论 5.4 的不可约、次临界结论；不声称已证明前置条件期望式、可约图的额外分类说明、后续例子或习题。本模块采用前批的真实多型灭绝/均值矩阵/Perron 定义；未重复统计前批源对象。

## 复核

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。在隔离缓存中直接编译本模块，复用已经验证的多型分支及既有 Perron 模块；20 个新公开声明（15 定理、5 定义）均逐一 `#check`/`#print axioms`，仅依赖允许的标准公理。精确验证一个完整源对象。未修改共享聚合入口、前批或已有线性代数证明。

聚合维护者集成后可运行：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.MultitypeTotalMean
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/MultitypeTotalMean_SOURCE_INDEX.jsonl
```
