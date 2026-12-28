# 《点集拓扑》紧集开外邻域基：Mathlib 直接复用

固定教材对象：引理154.3（47–52行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节一致。
整页 SHA-256 `6a85a15ff7e90b866ab99eea34133f26a5e4b1ed06b31e772291a57b360988de`；
原引理及证明47–52行 SHA-256 `d9320119d105f14a03c7f4740fc8120adc12132f14ef4cb8a00a24fc18a4203a`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-0244169472af2140](../../../source-anchors/book-point-set-topology/15403-compact-outer-basis-reuse.md)。

## 标准直接复用

Mathlib 已有真实整个紧集的邻域滤子正半径开膨胀基
`Metric.hasBasis_nhdsSet_thickening`，且非空集的开膨胀与原实际实值 infDist
严格小于半径定义精确等价（`Metric.mem_thickening_iff_infDist_lt`）。
开性、包含整集、任一含紧集开集内有一正半径开膨胀均有标准已有定理。
标准 `exists_nat_one_div_lt` 说明 1/(n+1) 作为正半径共末子族。
将这些定理结合半径单调性和标准滤子基限制即可**直接得到原引理**。
不重新证明标准紧开膨胀基或同义具名项目定理。
n+1 的自然数索引精确覆盖原 n≥1，绝无 n=0 分母。

[匿名实际 Lean 语义复核](../CompactOuterBasisReuse.lean) 四项：

1. 原非空 K 的每个真实集合 `{x | infDist x K < 1/(n+1)}`
   恰等于标准厚化（开膨胀）；
2. 完整原引理：每个实际 U_n 开、含整 K，任一含 K 的开外邻域 O
   都包含某一真实 U_n；直接调用原已有紧集正半径膨胀定理；
3. 对紧非空 K，同一实际 U_n 是整个集合真实 `𝓝ˢ K` 的标准 HasBasis，
   非对 K 中各点分别取邻域基；
4. 实际 `𝓝ˢ K` 可数生成，标准滤子基与共末正半径倒数列直接推得。
   此滤子性质甚至不需非空，原字面实值 infDist 公式仍保留非空假设。

Mathlib 原证不要求重复教材所选紧集与闭补集正距离参数的逐式论证
（已有标准蕴含）；此处直接复用而非再实现等价证明。
不计后续154.4或练习题。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1649 jobs 实际构建通过，无源警告；4匿名例真实编译。
10个标准声明准确模块及实际公理列入来源索引；
9个标准三公理，1个仅propext、Quot.sound。
Math Workspace正式独立书域页15403结构零错误和警告、issueCount0。实际相邻15401–03三页隔离结构扫描也零错误警告、三页issueCount全部0（仅结构扫描，不重计旧证明）。
无新增具名声明，所以不存在本地具名 Lean 锚匹配或本地 BuildPassed 锚；
来源索引 `status: mathlib` 及匿名真实构建核验1完整教材对象的标准复用，
0新增具名声明。独立四本地路径，未修改旧批、共享入口或受限范围，
未提交或推送。
