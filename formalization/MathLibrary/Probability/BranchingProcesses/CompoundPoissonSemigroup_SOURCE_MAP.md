# 复合 Poisson 指数跳跃的实际转移半群

对象：[第六章命题 6.4](../../../../books/branching-processes/06_many_ancestor_compound_poisson_limits.md)。
可从 Git 提交重放的固定教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；原全章 SHA-256 `8b93bc3999d8532e184268e44eb036739d977362a030683a8243855ee0277c0b`。独立审查结果 `review-s3-branching-processes-01-12-result` 的树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 和当前整章 SHA-256 均为 `03d984ff34403511325fee78fb73d7c2b1ecaa8e4186e1058efddc4c4fc67a74`，与提交版本仅例题 6.3 第31行的叙述修改有差别。命题 6.4 第37–43行和它的前置定义第35行、其他相关先行定义及变换公式逐字节相同。索引钉住提交版全文及上述精确对象片段哈希；没有把整章当前状态与提交版混同，也没有改动教材。以章 ID 和对象编号定位，未声称存在未经核验的 Math Workspace 稳定锚点。

## 命题 6.4：proved

### 真实的复合 Poisson 转移分布

- `nn_exponential` 将真实 Mathlib 指数分布从实数推前至非负实状态空间，正率时为概率测度；`nn_exponential_real_laplace` 使用已核验指数分布的实际 Laplace 变换及非负支持。
- `iid_nonnegative_sum_law` 对实际独立的有限跳跃乘积空间取和的分布，并证明实 Laplace 积分等于单跳变换的幂，包含零跳时的空和。
- `compound_exponential_law` 采用标准 Poisson 计数质量的加权概率测度混合；`compound_exponential_law_eq_independent_random_sum` 还严格证明它恰等于真实独立 Poisson 计数与无限 IID 指数跳跃流的乘积空间在实际随机和函数上的推前。有限流前缀的联合律从无限乘积空间独立坐标推导，不预设随机和的变换或分布。
- `poisson_real_pgf` 由标准 Poisson 质量及指数级数得到计数生成函数；`compound_exponential_real_laplace` 从实际有限独立跳跃积和混合积分求得实际复合分布的 Laplace 变换。
- `branching_transition` 对正时间 t 使用参数 x/(at) 的 Poisson 计数及 rate 1/(at) 的指数跳跃；时间零使用 starting size x 的 Dirac 测度。证明各个 a>0、t,x≥0 的核为概率测度、x=0 时退化为 δ_0、t=0 时为 δ_x。`measurable_branching_transition` 用可数 Poisson 权重与固定跳跃和测度证明 x↦P_t(x,·) 的可测性，特别是每个 Borel 集的取值可测。
- `branching_transition_laplace` 对全部非负 Laplace 参数证明真实核的变换是 exp(−x v_t(λ))，其中 v_t(λ)=λ/(1+atλ)，包括零时间。

### Laplace 唯一性与半群

- `nn_compact_exp` 是 exp(−y) 的连续单射（原始状态非负），并建立其可测嵌入。`nn_compact_law_moment` 将推前紧区间概率测度的每个整数幂矩真实对应到原概率测度的 Laplace 参数。
- `nn_probability_eq_of_laplace_eq` 复用已经内核验证的 `unitInterval_power_moments_tendsto`（基于 Weierstrass 多项式逼近），以常值序列和弱概率极限唯一性推出紧区间概率测度相等，再由可测嵌入推前的单射性得到原非负概率测度相等。没有将 Laplace 唯一性作为假设。
- `branching_v_comp` 证明 v_s∘v_t=v_(s+t) 的代数恒等式。
- `branching_transition_semigroup` 对真实可测概率核的 `Measure.bind`，用非负积分换序与实际变换计算，最后以非负测度 Laplace 唯一性得到两真实概率测度精确相等。`branching_transition_semigroup_apply` 以及 `branching_transition_semigroup_real_apply` 分别给出所有 Borel 集的非负积分和普通实概率积分陈述，完整对应原文式（6.3），零时间和零起点皆含。

未声称离散联合极限定理 6.1、推论 6.2 的有限样本零点质量极限、移动代数的式（6.4）或练习已经形式化。本次完整证明命题 6.4 的实际复合 Poisson 转移律及其半群；重用的指数变换与紧区间幂矩收敛不重复统计作新源对象。

## 复核

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。直接内核编译本模块，隔离缓存复用已核验的分支过程模块。37 个新增公开声明（27 定理、10 定义）逐一 `#check`、`#print axioms`，依赖许可公理子集。精确验证一个完整源对象。未改共享聚合入口、前批或源教材。

聚合维护者集成后可运行：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.CompoundPoissonSemigroup
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/CompoundPoissonSemigroup_SOURCE_INDEX.jsonl
```
