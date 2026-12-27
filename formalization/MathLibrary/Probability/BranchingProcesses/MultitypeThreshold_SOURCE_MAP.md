# 多型分支过程：实际复谱半径的灭绝门槛

对象：[第五章定理 5.3](../../../../books/branching-processes/05_multitype_extinction_and_mean_matrix.md)。
教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；全章 SHA-256 `0e31f6d045ac4b24278befba4c801121d77d70b8e000371636cdb2151f149fdd`，与独立审查结果 `review-s3-branching-processes-01-12-result` 的树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 及当前章节字节相同。索引记录固定版本和精确行范围、哈希；使用书籍章 ID 和对象编号定位，未声称有未经验证的 Math Workspace 锚点。

## 定理 5.3：proved

### 实际模型、均值、谱半径

- 使用先前 `MultitypeExtinction` 模块独立验证过的真实类型标号分支过程与闭单位立方上的最小不动点。亲本各型计数分量允许任意相关；只在不同顶点的完整向量之间独立。
- `typed_mean_extended` 定义为实际计数坐标的非负积分，`typed_mean_matrix` 为其实数化；`typed_finite_mean` 明确要求每一扩展均值非无穷，`typed_mean_matrix_eq_integral` 与 `typed_mean_matrix_hasSum` 分别证明通常期望及有限联合质量级数对应。
- `typed_mean_connected` 使用正均值条目所定义的型图，允许同顶点的长度零路径。复用仓内已发布的 `PeriodicNonnegativeMatrices.irreducible_perron_vectors`（实际复谱半径正左右 Perron 向量）及 `irreducible_iff_stronglyConnected`（非平凡类型集合上的两种连通定义等价）。`typed_mean_perron` 另外处理原文图连通定义允许的唯一类型、零矩阵边界：左右向量常数一，谱半径零。没有额外假设原文不要求的非周期性或正性幂。
- `typed_survival_eq_complement_probability` 把存活向量精确连接到真实最终空代事件的概率补，而非数值模型的另一个不动点。

### 真实缺陷和次临界

- `typed_defect_bounds` 从固定有限子代向量的实际子标签乘积逐因子证明 `1−∏(1−h_j)≤ΣK_j h_j`；`typed_defect_strict_of_multiple_children` 在所有 h_j 严格正、真实孩子数至少二时证明严格不等式。
- `typed_defect_hasSum`、`typed_weight_mean_hasSum` 将上述量连接到真实联合质量级数和均值矩阵，并证明取期望所需的可和性。`typed_survival_le_mean` 由实际灭绝不动点推出 h≤Mh。
- `typed_subcritical_extinction` 左乘正 Perron 向量。若有一个实际存活概率为正，则得到严格正的 wᵀh 且 wᵀh≤ρwᵀh；在 ρ<1 下矛盾。采用等价的不动点证明而不预设或重写教材的 Markov 条件均值递推。

### 超临界

- `typed_defect_directional_deriv` 证明单个固定子代向量的有限乘积多项式沿 v 在零点的真实导数。`typed_supercritical_supersolution` 先用实际有限均值 Mv>v 为每型取得有限部分和见证，随后只对有限部分缺陷多项式求导，避免假定无限级数可逐项微分；由所有未纳入项非负，有限部分缺陷下界即可给出整个实际 PGF 的严格超解。有限型取共同正 ε 保证 s=1−εv 在立方体内且所有分量小于一。
- `typed_eventual_extinction_le_of_supersolution` 逐次比较真实空代概率迭代及其极限。`typed_supercritical_survival` 由真实 q≤s 且 s_i<1 得每型真实存活概率严格正。这证明原文结论且不需要直接建立完整无限函数的可微性。

### 临界双分支

- `typed_survival_of_mean_edge` 由实际正均值边得到正质量子代原子，证明正存活概率沿此边向祖先型传播。`typed_survival_positive_all_of_connected` 沿型图路径反向传播。
- `typed_critical_multiple_extinction` 在至少一种类型以正概率产生两名以上子代时，从正质量原子获得严格实际期望缺陷。若有正存活分量则全部分量正，于是 wᵀh<wᵀMh=wᵀh 矛盾，得所有类型 q_i=1。
- `typed_critical_single_child_chain` 当每种类型产生两名以上子代的概率为零时，实际均值矩阵行和≤1，正左 Perron 向量和 ρ=1 强制每行和恰为一。对真实子代联合律证明总数不等于一的事件零测，故每型恰一子代几乎必然。利用实际潜在标号坐标边缘律及可数交事件，证明几乎必然所有标号各有一个孩子；再由确定性代人数递推证明真实家系所有代人数同时恒为一。

完整覆盖定理 5.3 所有三种谱半径与两种临界情形。未宣称其前置条件均值矩阵递推、后续示例、推论 5.4 或习题已形式化。线性代数 Perron 定理属于复用的现有证明，不作为新源对象重复统计。

## 复核

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。直接编译本模块，隔离缓存中使用先前已核验的分支模块以及已发布的 Perron 模块（`PeriodicNonnegativeMatrices.lean` 原始 SHA-256 `2bc5253633d18b7eb5c036cee2a43d3af21db0b9f0d302a21b5a5865d84b7699`，`PerronFrobenius.lean` SHA-256 `09349aea0167c703b3dfbb2a1550aa112bac9dab45da4a115d9e78d0c378022b`）。33 个新增公开声明（25 定理、8 定义）及 2 个复用 Perron 依赖声明逐一 `#check`、`#print axioms` 检查，仅依赖允许的标准公理。核验一个完整源对象、33 新公开声明；复用两声明不重复计数。没有修改共享聚合入口或前次释放的模块。

聚合维护者集成后可运行：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.MultitypeThreshold
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/MultitypeThreshold_SOURCE_INDEX.jsonl
```
