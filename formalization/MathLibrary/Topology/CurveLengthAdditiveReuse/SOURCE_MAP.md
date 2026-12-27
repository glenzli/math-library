# 《点集拓扑》抽象度量曲线长度的区间可加性：Mathlib 直接复用

固定教材对象：第179章命题179.1（第29–36行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格独审 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及固定 Git、当前整文件逐字一致。
整文件 SHA-256 `41a7e80d9bd76ba943830d7621b1c4799c6e11b7a5c38f78d04f04509ab22b19`；
定义及命题7–36行 SHA-256 `177237b05a10d36e8093c729058546fdbf3e6100b5669a2528bef006d6a830e9`；
命题29–36行 SHA-256 `94cf0d10ce2bef7e32869e52c05c6bbb6fceac5f88dcfbbf3e46a08f0b915eda`。

[匿名 Lean 语义复核模块](../CurveLengthAdditiveReuse.lean) 对应
[稳定锚 h-e2acfebdfff3565e](../../../source-anchors/book-point-set-topology/17901-curve-length-additive-reuse.md)。
实际独立书域页 book-point-set-topology/17901。

## 数学语义与标准复用

原文抽象度量空间内的曲线长度是严格递增有限端点分点距离和的扩展非负实数上确界。
Mathlib 已有标准 eVariationOn.Icc_add_Icc 给出相邻区间的准确等式，
不要求长度有限；eVariationOn.subsingleton 给单点区间长度零。
没有新增同义具名定理。

六个匿名实际验收例：
1. 原文真实扩展非负实数区间切分等式，包含端点切分；
2. 单点区间零长；
3. 复用 eVariationOn.eVariationOn_eq_strictMonoOn 给有限严格递增点列上确界；
4. 实际证明**教材严格端点分点上确界**等式。对任有限严格递增序列，
   在缺左/右端点时才分别插入端点（l,r 为0或1），证明新序列依然严格递增且
   端点完全符合，原有限和作为新有限和的中间部分，添加项均非负；反向因
   端点分点是已有上确界候选。没有用含重复分点或不含端点的代理定义代替原文。
5. 用 edist_dist 和 ENNReal.ofReal_sum_of_nonneg 证明有限扩展距离和
   正好是原普通实距离和嵌入扩展非负实数。
6. 对只在闭区间定义的真实函数构造同区间逐点相等的环境扩展，并验证
   真实切分等式，避免偷换原函数定义域。

这些标准结果不需要连续性，故覆盖原文连续曲线。只涉及纯抽象度量拓扑。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1499 jobs 成功，最终无警告；
六个匿名例真实编译。五个实际标准声明均真实公理打印，经 source verifier 回放，
仅依赖标准 propext、Classical.choice、Quot.sound。
固定原文整文件/片段哈希及正式稳定锚经 source verifier 验证。

实际书域17901 issueCount=0；独立 Math Workspace prepare、lean verify/capture/build/coverage/
dependencies 全部完成，独立零错误警告；与前后17802、18101联合扫描
2个跨章编号间距chapter-gap警告、零错误。
索引 status=mathlib，1标准复用对象、0新命名声明；coverage列无本地具名Lean锚，
按实际验证的Mathlib索引统计，不冒充本地BuildPassed项目证明。
未修改旧批、共享入口、教材或配置。
