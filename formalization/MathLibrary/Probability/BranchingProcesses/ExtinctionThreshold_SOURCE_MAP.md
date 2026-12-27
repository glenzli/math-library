# 分支过程：包含无穷均值的灭绝判据与固定点分类

对象：[第一章](../../../../books/branching-processes/01_introduction_to_branching_processes.md) 例题 1.8、命题 1.9、练习 1.5 及[配对题解](../../../../books/branching-processes/SOLUTIONS.md#第一章)。固定教材来源 `60824fdc9169614e9c27d38686b90b4f7387a47f`，历史独立严格证明审阅 `review-s3-branching-processes-01-12-result` 对应树 `083c09d9b60ecfa0da121702cf13f266519eb53b`。教材完整第一章及本题配对题解区间与该树和当前字节一致。沿用既有书册清单定位和 Markdown Book 练习/题解标识，未制作虚假 h-*，未修改教材。

[ExtinctionThreshold.lean](ExtinctionThreshold.lean) 复用已验证的实际 IID 标签家系、有限代递推和真实灭绝概率最小固定点。新内容：

- **扩展均值。** `offspring_mean` 是 ℝ≥0∞ 中的非负级数 ∑ k pₖ，且与实际非负积分相等。均值发散可以为 ∞；不依赖实数的发散 tsum 约定。
- **确定性一子代例。** p₁=1 推出每个标签以概率一取值1，标签可数则几乎必然全体同时为1。由实际递推得到全部代人数同时为1，从扩展均值和 PGF 精确得 m=1、q=0、单位区间全部是不动点。
- **半开区间缺陷。** `extinction_defect_hasSum` 用严格 HasSum 证明 D(s)=(1−f(s))/(1−s)=∑ pₖ∑ⱼ<ₖ sʲ，含零计数的空和。即使 m=∞，该 D 仍有限且收敛。定理给 f(s)−s=(1−s)(1−D(s))；有限均值上界，以及正质量 k≥2 情形的严格上界均精确证明。若所有 k≥2 质量为零，则 p₀=1−p₁，D=p₁。
- **临界与超临界。** 非确定性一子代且 m≤1，则所有 s∈[0,1) 有 f(s)>s。m>1（包括 ∞）由 ENNReal 级数的上确界选有限部分均值和>1，在有限多项式连续性下找到 0<t<1，满足 f(t)<t；调用已证明的真实迭代上界 q≤t，因此 q<1，无需再支出介值定理。得完整 `branching_mean_extinction_criterion`。
- **不动点精确分类。** 当存在 k≥2 正质量时，严格证明 D(t)−D(s)≥pₖ(t−s)，于是 D 在半开区间严格递增。否则线性公式排除任何小于1的固定点（p₁≠1）。得到半开区间唯一性，并对任意非确定性一子代律给出闭区间固定点集合：m≤1 时为 {1}，m>1 时恰为 {q,1} 且 q<1。练习 1.5 的题解所有数学结论与规定方法匹配。

本次 **3 个新增 proved 原对象，1 个 conclusions_matched 题解**，20 个新增公开声明（3 定义、17 定理）。与前批已覆盖的9个原对象不重复，且不声称第一章所有习题或第二章增长极限已经覆盖。Mathlib 已有的几何和、拓扑、有序级数与概率论基础直接复用，未访得现成分支过程临界判据。没有自定义公理、占位符或 unsafe。

## 验证

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。在前批两个同字节的私有 olean 依赖上独立编译精确本模块，无警告。使用私有 olean 导入重放全部20个公开声明的 `#check` 和真实 `#print axioms`，公理只用允许的 propext、Classical.choice、Quot.sound。现有 `verify_sources.verify_index` 核验3个源对象、20个去重声明及配对题解。没有改共享入口。

待共享维护者集成后验证：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.ExtinctionThreshold
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/ExtinctionThreshold_SOURCE_INDEX.jsonl
```
