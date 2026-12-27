# 《点集拓扑》抽象长度空间的近似中点与真度量精确中点

固定教材对象：第180章命题180.1（第35–39行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格独审 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`），
固定 Git、独审和当前整文件逐字一致。
整文件 SHA-256 `b1bf578f77063a9277aa243690c8f63185de2828a1ea2798ca553f0e834f3d72`；
定义及命题7–39行 SHA-256 `81b74defc483b494ca06fe0abd89f9ca81f9b380a38e04e7860c03ac40c45a3e`；
命题35–39行 SHA-256 `f85a2f8359f4126ecf22e396ac4b18461d2a321fdcd03f6cfb6414dc21ac16e3`。

[真实 Lean 模块](../LengthSpaceMidpoints.lean) 对应
[稳定锚 h-b202da64fc9216f8](../../../source-anchors/book-point-set-topology/18001-length-space-midpoints.md)。
实际独立书域页 book-point-set-topology/18001。
依赖此前已释放的 [CurveArclength](../CurveArclength.lean)，实际固定依赖模块
SHA-256 `b5736ac99c3c9157d07338fc3936d6967a9f54fc85fc1f1fd1916596b1df3c6f`。

## 数学语义与实现

使用真实 MetricSpace X。定义 IsLengthSpace 为任实际点对 x,y、任正实误差，
有真实连续曲线（在 Icc 0 1 上 ContinuousOn）、精确端点匹配、实际扩展
变差至多原实距离加误差。intrinsicDistance 为所有真实匹配端点连续曲线
subtype 上 eVariationOn 的扩展非负实数下确界；不存在曲线时空族下确界自然为 top。
支持定理 isLengthSpace_iff_intrinsicDistance 真正证明教材两描述等价：
任曲线长度以端点距离为下界，任精度逼近给真下确界上界；反向由严格上界下确界
取得候选曲线。并非把近似中点本身当作长度空间定义。

- exists_approximate_midpoint：从误差2ε的真实曲线得实际有限长度 L。
  复用前批真实 CurveArclength 连续累计长度及 naturalParameterization，
  参数0、L处精确对应原端点；取实际参数 L/2 的曲线点，1-Lipschitz 两边距离
  都控制为 D/2+ε。包括零长度。
- exists_exact_midpoint：对1/(n+1)选择真实逼近中点，全部落在固定实际紧闭球；
  以 IsCompact.tendsto_subseq 取严格递增指标的真实收敛子列。误差趋零、
  真实距离连续和极限序给两距离≤D/2，由三角不等式迫使两者皆等于D/2。
  未用几何或最短曲线的其他假设。这是纯抽象度量拓扑。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1793 jobs 成功，最终无警告。
三个外部真实例：原内在距离定义到近似/精确中点两个结论、实际单点长度空间。
本次新增2公开锚定定理、2支持定义、1支持等价定理，五个实际命名声明
的公理均仅依赖标准 propext、Classical.choice、Quot.sound；
source verifier 实际重放1 proved记录与5声明、精确原文及稳定锚。

实际新页18001单页独立prepare issueCount=0、零错误警告。
含实际17903依赖源码和旧锚的隔离投影，因跨章编号间距一处 chapter-gap
warning、零错误（18001 issueCount=1/attention，仅为chapter-gap）。
真实 Math Workspace lean verify/capture/build/coverage/dependencies：
2 matched/current/BuildPassed、4锚定声明、0 unknown，其中本次仅新增1来源对象、
2锚定定理和3辅助声明，既往依赖的锚和源码均不改动。未触旧批、共享入口、
教材或配置。
