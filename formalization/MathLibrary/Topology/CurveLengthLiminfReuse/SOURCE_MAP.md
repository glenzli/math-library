# 《点集拓扑》抽象度量曲线长度的下半连续性：Mathlib 直接复用

固定教材对象：第179章定理179.2（第42–53行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格独审 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及固定 Git、当前整文件逐字一致。
整文件 SHA-256 `41a7e80d9bd76ba943830d7621b1c4799c6e11b7a5c38f78d04f04509ab22b19`；
原定义7–17行 SHA-256 `e69df508c45d75d0589250f2001355179e6566a286ca791b10013ccb7ae78bbf`；
定理42–53行 SHA-256 `eb4b5528f45c5ac4abd8238077c25b0c0ab65e875b9f695dbd5d665dbcd11135`。

[匿名 Lean 语义复核模块](../CurveLengthLiminfReuse.lean) 对应
[稳定锚 h-ef6aaa60abf76115](../../../source-anchors/book-point-set-topology/17902-curve-length-liminf-reuse.md)。
实际独立书域页 book-point-set-topology/17902。

## 数学语义与标准复用

同章179.1的 [严格端点分点语义验证](../CurveLengthAdditiveReuse.lean)
已实际证明 eVariationOn 的严格端点分点上确界等式，及有限扩展距离和为
真实普通实距离和的嵌入；该模块实际 SHA-256
`3b8c2b334f8af8c67d5730224a31226a818b00c3cf1b514aca997f569c6b78a6`。
本模块无该模块的编译依赖，不重复新建长度定义。

标准 Mathlib eVariationOn.lowerSemicontinuous_aux 给任真实逐点收敛函数，
对每个低于极限真实变差的数值 v，最终变差均大于 v。
Filter.le_liminf_iff 将其准确转为扩展非负实数的 liminf 不等式；
TendstoUniformlyOn.tendsto_at 及 TendstoUniformly.tendsto_at 由真实一致收敛
给逐点收敛。六实际匿名例分别检查：
1. 原文一致收敛下的扩展 liminf 不等式；
2. 原文证明指出的更强逐点收敛下同一 liminf 结论；
3. 极限长度为顶元素时，右边实际 liminf 也是顶元素；
4. 由 Filter.Tendsto.dist、tendsto_finset_sum 给真实任有限分点
   普通实距离和的收敛，对固定分点无需一致收敛；
5. 由 eVariationOn.lowerSemicontinuous_uniformOn 给实际一致收敛
   函数空间拓扑中的下半连续性；
6. 对真实闭区间 subtype 域上的函数构造逐点相等的环境扩展，验证
   一致收敛时原曲线长度的实际 liminf 结论。

不要求连续性，涵盖原文连续曲线及无限长度。索引 status=mathlib，
1个标准复用对象、零新增命名声明，只涉及纯抽象度量拓扑。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1499 jobs 成功，最终无警告，六匿名例全部真实编译。
七个已有标准声明全部真实公理打印，经 verify_sources.py 回放：
六个仅依赖标准 propext、Classical.choice、Quot.sound，
一个仅 propext、Quot.sound。固定原文整文件/片段哈希、正式锚经过 source verifier 验证。

实际书域17902 issueCount=0，独立 prepare 与相邻17901联合 prepare
均零错误警告；独立 Math Workspace lean verify/capture/build/coverage/
dependencies 均结束。0本地新具名Lean锚，coverage如实列无本地具名锚，
按实际验证的Mathlib索引计复用，不冒充本地BuildPassed项目证明。
未修改旧批、共享入口、教材或配置。
