# 《点集拓扑》有限长度抽象度量曲线的唯一弧长参数化

固定教材对象：第179章定理179.3（第59–78行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格独审 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）与固定 Git、当前整文件逐字一致。
整文件 SHA-256 `41a7e80d9bd76ba943830d7621b1c4799c6e11b7a5c38f78d04f04509ab22b19`；
原长度定义7–17行 SHA-256 `e69df508c45d75d0589250f2001355179e6566a286ca791b10013ccb7ae78bbf`；
定理59–78行 SHA-256 `f167477dd0a5e836d70d453df220c4911ba07573157f97dd732f42f75aedcdd4`。

[真实 Lean 模块](../CurveArclength.lean) 对应
[稳定锚 h-0a46abac971edb00](../../../source-anchors/book-point-set-topology/17903-curve-arclength.md)；
实际独立书域页 book-point-set-topology/17903。
[同章179.1语义复核](../CurveLengthAdditiveReuse.lean) 已准确核验严格端点分点上确界与
普通实距离和的实际嵌入（模块 SHA-256
`3b8c2b334f8af8c67d5730224a31226a818b00c3cf1b514aca997f569c6b78a6`），
本模块无其编译依赖，不重新定义长度。

## 数学语义与实现

实际 MetricSpace X，参数为实闭区间 Icc a b，有限长度由真实
BoundedVariationOn γ (Icc a b) 表示，连续性只要求 ContinuousOn γ (Icc a b)。
函数在闭区间外的值无关。Mathlib 已有自然参数化和单位速度定理以及
有界变差的左右局部趋零事实；未发现原文包含累计量连续满射、真实闭区间唯一
因子及内部区间长度的整个结论。直接复用这些标准基础，新增证明完整源语义。

- 私有 continuousOn_cumulative：给任 t，使用原函数真实左右连续推出
  两侧小区间的实际变差趋零；真实有符号变差加法把累计量表示为其在 t 的值
  加右变差实值减左变差实值，故得真实 ContinuousOn。
- 公共 cumulative_and_arclength：逐点证明累计量等于每个前缀的实际长度；
  真正非减、连续且像恰为 Icc 0 L。标准 naturalParameterization
  与累计量复合在实际度量空间精确等于原曲线（不只是伪距离零）。
  标准单位速度给任何子间隔的扩展变差 ENNReal.ofReal (v-u)；
  结合两点距离不超过变差得真实 LipschitzOnWith 1；满射保证其他所有
  因子在实际定义域内逐点相等。
- 公共 arclength_existsUnique_subtype：给教材实际闭区间 subtype 域上
  真正的函数存在唯一量词（不是仅环境 EqOn）；验证真实 LipschitzWith 1，
  以及每个内在 Icc 子区间上的实际变差，使用标准单调参数变化变差等式识别
  子类型区间与环境区间的变差。原因子分解的输入参数也存在真实子类型成员证明。
  因 Lipschitz 连续，得到教材所称的曲线。

不要求环境完备、可分、正长度或最短性，涵盖 L=0。本对象只讨论纯抽象
度量拓扑及上述数学证明。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1777 jobs 成功，最终零警告。三个外部导入例实际编译：
累计量连续满射、真实闭区间域的 Lipschitz 与内在子区间长度、常值曲线
真实 L=0 且同一存在唯一结论。2公开锚定声明和1私有支持证明的实际公理
均仅为标准 propext、Classical.choice、Quot.sound。
source verifier 重放1 proved记录、2公开声明公理、固定原文及片段哈希、正式锚。

实际 Math Workspace prepare、lean verify/capture/build/coverage/dependencies：
1 matched/current/BuildPassed、2锚定声明、0 unknown；实际书域17903 issueCount=0。
独立 prepare 和同章17901/17902联合 prepare 均零错误警告。先前两个同章
对象维持原样，三个编号实际覆盖；本次仅新增1完整proved对象，未修改任何旧批、
共享入口、教材或配置。
