# 《点集拓扑》Kuratowski 上下极限的序列判据

固定教材对象：第181章命题181.1（第30–37行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格第二轮独审 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）。
固定整文件 SHA-256 `0b3845b53215395a4c6a314e5661728d6a86e2ec036fd1c5697127099d05f97f`，
独审/当前整文件 SHA-256 `736bc1e7931dc6832797d7d0d484de7973164ed5d08a37b94c24cec0af3f0a54`；
差异此前已记录仅第41行无关示例，未触差异。
上下极限定义和本对象7–37行逐字一致 SHA-256
`506574531311d7d0138ba37ce9b06e8dc194d5039898adc38eecc25cf287dff6`；
命题30–37行 SHA-256 `c1f2ecdf12cca9ed3ccc9a1d6f161e6652cad760f7568f1d21a0f33f69c5fc6f`。

[真实 Lean 模块](../KuratowskiSequential.lean) 对应
[稳定锚 h-e0425e0b0b6ed167](../../../source-anchors/book-point-set-topology/18101-kuratowski-sequential.md)。
实际独立书域页 book-point-set-topology/18101。
真实依赖 [KuratowskiLimits](../KuratowskiLimits.lean) 当前与 Git HEAD 逐字一致，
SHA-256 `27090358a2a1287ea56025935ba1acb8927a3464eb3dfd209e7858514d2e3e64`。

## 数学语义与实现

直接复用已有项目真实上、下极限定义，不重造对象。
不要求输入集合为闭、非空，也不要求环境为真度量空间。
Mathlib 有真实可数生成滤子序列选择与严格递增抽取、infDist等基础事实，
未找到原任意集合列上下极限的完整双向序列判据。

1. upperLimit_iff_subsequence：上极限条件给乘积滤子 atTop × nhds x
   上真实关系图形的频繁命中，从任何最终指标和任一邻域联合选择实际成员；
   由可数生成滤子选始终在图形中的实际收敛点序列，第一坐标趋于无穷，
   再严格递增抽取保留第二坐标趋于 x。反向利用严格递增指标趋于无穷，
   以及第二坐标最终进入开邻域，得到真实频繁命中。
2. lowerLimit_iff_sequence：由全空间命中推出输入集合最终非空。
   在非空阶段，用 infDist_lt_iff 实际选取成员，其距离严格小于
   infDist x (F n) + 1/(n+1)；空阶段选 x。
   任正 epsilon，由开球命中得 infDist 最终小于 epsilon/2，
   而1/(n+1)最终小于 epsilon/2，从而真实点列度量收敛。
   最终成员成立，反向由最终成员和最终邻域命中直接得到下极限条件。
   真实过滤器 Eventually 在 atTop 等价于教材显式阈值 N；
   不要求早期空集合也有成员。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1649 jobs 成功，真实依赖固定；
三个外部导入例实际编译：显式 N 量词、初项空的下极限、所有奇项为空的上极限。
2个公开锚定声明，均实际仅依赖 propext、Classical.choice、Quot.sound。
source verifier 验证1个真实proved记录、2声明公理回放、精确原文/片段哈希及稳定锚。

Math Workspace prepare、lean verify/capture/build/coverage/dependencies 实际完成：
投影含既有KuratowskiLimits锚，2 matched/current/BuildPassed、3锚定声明、0 unknown；
本次仅新增1来源对象、2声明。实际书域18101 issueCount=0，独立prepare零错误警告。
与相邻17802及18401页联合扫描2个跨章编号间距 chapter-gap 警告、零错误；
不调整原章181.2/181.3旧锚路径，不改任何旧批、共享入口、教材或配置。
