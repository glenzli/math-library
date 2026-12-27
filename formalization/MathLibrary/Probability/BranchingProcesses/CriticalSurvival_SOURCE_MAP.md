# 分支过程：临界家系存活概率的严格渐近

对象：[第三章](../../../../books/branching-processes/03_critical_branching_survival_limit.md) 引理3.1、定理3.2、例题3.3。教材固定来源 `60824fdc9169614e9c27d38686b90b4f7387a47f`，与已结束的独立证明审阅 `review-s3-branching-processes-01-12-result`（树 `083c09d9b60ecfa0da121702cf13f266519eb53b`）以及当前第三章完整字节相同。以原有书册定位及精确字节区间/哈希关联源对象，无虚构稳定锚点，无教材修改。

[CriticalSurvival.lean](CriticalSurvival.lean) 复用前批实际计数标签家系、灭绝递推、最小根与有限/无穷均值的灭绝判据，补齐一般有限正方差临界家系的非平凡渐近结论。

## 引理3.1：精确二阶余项与支配级数收敛

教材用积分 Taylor 余项。本次采用完全等价的有限双几何和
$$
R_k(s)=\sum_{j<k}\sum_{i<j}s^i,
\qquad R_k(s)(1-s)^2=s^k-1+k(1-s).
$$
k=0,1 对应零多项式；任意自然数 k 的恒等式严格证明。在 0≤s≤1 时 0≤Rₖ(s)≤k(k−1)/2，且 Rₖ(1)=k(k−1)/2。该替代证明无需对无限级数形式微分，也不引入三阶矩或统一有限支撑。逐项界受真实有限二阶矩支配，使用 Mathlib 的支配级数收敛定理。临界均值一令加权余项在 s→1 时为通常方差的一半。已证明本模块的方差级数等于 Mathlib 概率方差，且正实值方差蕴含实际有限二阶矩（无限扩展方差在 Mathlib 实值约定中为零），所以没有额外强化假设。得到真实 little-o 语句和对整个 (0,1] 的 0<g(u)≤u。右趋0在有界区间 Ioc 0 1 内表达；其零点右邻域滤子与从右趋0相同。

## 定理3.2：真实存活事件的极限

定义的存活概率是实际空代事件补集质量，已证明正是代人数>0的概率。原 IID 标签与质量律推出递推 uₙ₊₁=g(uₙ)，不是假设递推。均值一和正方差排除确定性例外，前批临界判据与测度对递增并集的连续性证明 uₙ→0；逐代严格正和递减也已证。由缺陷商趋 σ²/2 推出相邻项比值趋1及倒数增量极限；用整数范围精确望远镜求和及 Mathlib 已有 Cesàro 收敛，再取倒数得 $n\mathbb P(Z_n>0)\to 2/\sigma^2$。未借入渐近式、条件规模分布或有限三阶矩。

## 例题3.3

直接从质量 p₀=p₂=1/2 得均值一、方差一及有限二阶矩；PGF=(1+s²)/2；实际递推 uₙ₊₁=uₙ−uₙ²/2，前三个非初始存活概率正为 1/2、3/8、39/128。应用已完成的定理得 nuₙ→2，与 uₙ∼2/n 等价；并独立给出相邻项比值趋于1。

新增3个完全对应的 proved 原对象；25个新公开声明（5个定义、20个定理）。不重复前批已覆盖的12个不同原对象。第三章定理3.4的条件规模极限、矩递推段和章末习题未被本批宣称覆盖。没有自定义公理、占位符或 unsafe。

## 验证

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。独立精确模块编译到任务私有 olean，依赖前批同字节的三个模块（概率生成函数、标签家系、灭绝判据）和 Mathlib 标准方差、支配级数与 Cesàro 定理。导入后真实重放本批全部25个公开声明的 `#check` 和 `#print axioms`，均仅使用允许的 propext、Classical.choice、Quot.sound。现有 `verify_sources.verify_index` 检查3个源对象和25个唯一声明。本模块独立编译无警告；未改共享入口。

待聚合维护者集成后验证：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.CriticalSurvival
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/CriticalSurvival_SOURCE_INDEX.jsonl
```
