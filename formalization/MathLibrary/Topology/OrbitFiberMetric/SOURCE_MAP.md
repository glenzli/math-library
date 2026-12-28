# 《点集拓扑》紧等距群作用的真实纤维商度量

固定对象：命题156.3（65–89行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-145-156-done`（结果树
`f47ebc6afd3283557042c4420dadd6a3e1cfe339`）及当前整页字节一致。
整页 SHA-256 `224fcc8893a42c75164b63107921596321e6095ba1f59efbcd24e836f3de0068`；
群作用原假设63行 SHA-256 `76ea03c100197586d76d18f8a06573062750a335242d2035b99001fbf7f28fc3`；
原命题65–89行 SHA-256 `bdbb9217e043b075113b05f8fb67538feae41b97905990e32ade8f4ae09c4f07`；
原上下文63–89行 SHA-256 `47a53e741fe619dff7ccab38797fc1a2741aaf3796a5a3c13b9926399977b607`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-4139fb59f6fa0e38](../../../source-anchors/book-point-set-topology/15603-orbit-fiber-metric.md)。

实际前批156.1与172.3及传递依赖确切文件 SHA-256（逐字一致并真实重新编译）：

- [FiberHausdorffMetric](../FiberHausdorffMetric.lean) `e0ec107b68c8170779c0fa07488697cf77499e6c26f2c67a8c7c1d4265d85329`
- [CompactActionPolishQuotient](../CompactActionPolishQuotient.lean) `78efc61f59d8c399119aef8941d0e933ddd2420692777c7cb1c5997836489bce`
- [CompactActionInvariantComplete](../CompactActionInvariantComplete.lean) `f651e42334cf00bc8fe512733a59ab6564d3187a57a5d87e79a138eac254c723`
- [CompactActionInvariantMetric](../CompactActionInvariantMetric.lean) `1aec2e8d825c4364595b54542fd08a68b83547d44875d777688ac34c5b437cf3`

## 实际数学与已有结果的复用

任意紧拓扑群 G 连续等距作用于度量空间 X，真实轨道商
Q = Quotient (orbitRel G X)，q 为真实投影。

- 标准 Mathlib 已有真实轨道投影连续、开、闭和满射；
  轨道由紧群的连续像得到实际紧纤维。171.2 前批已匿名核验这些标准结论，
  本处不重新证明标准定理，只用组合构造
  [模块](../OrbitFiberMetric.lean) 的 `orbitProjection_proper`
  （真实 IsProperMap，原连续、闭和紧纤维条件），供一般度量构造依赖并核查。
  原开、完美、满射五条件外部真实例直接组合验证。
- `fiber_eq_quotientOrbit`：对实际轨道商元素归纳，精确证明前批156.1一般
  `fiber` 的实际 NonemptyCompacts 对象等于前批172.3的实际
  `quotientOrbit` 对象（载集正是原轨道），不增设更强条件。
- `fiberMetric_eq_quotientMetric`：新的实质连接。
  以两实际紧轨道对象相等证明所有实际底点对的距离相等，
  通过 MetricSpace.ext 证明**两个真实 MetricSpace 结构整体相等**，
  不只是拓扑相等、等距或代表式相似。
- `fiberMetric_dist_min`：直接调用原已严格实际形式化
  `CompactActionPolishQuotient.quotientMetric_dist_min`，
  经上述结构等式把达到最小值的真实结论迁移到第156.1章的一般纤维距离。
  对任意 x,y，有真实 g∈G 使该实际底距离等于 dist x (g • y)，
  且对所有 h∈G，此值≤dist x (h • y)。外部实例另外验证其真实实数 sInf
  及最小值达到、原商拓扑相容。
  不重新制造原172.3已有距离最小值证明，也无另造竞争的轨道度量。

本次计一个原编号命题156.3的真实构造连接，已存在的172.3、
171.2及标准库对象不重复计数；不计后续例子。纯抽象拓扑，无应用。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1893 jobs 实际编译通过无源警告，5外部真语义例通过：
原五映射条件，度量结构等式，商拓扑相容和取得最小值，真实 sInf，
实际纤维/轨道载集相等。4公开锚定、1私有辅助实际标准三公理回放。
来源索引1新增对象4声明真实核验。

含旧固定依赖的实际投影 5 matched/current/BuildPassed、24锚定声明
（本次新增4）、0 unknown。全依赖旧3页系统域 `__workspace__` 同编号01
实际产生2个 duplicate-chapter 错误和2个旧 gap 警告；
该编译投影只有15601/15603导致1个临时缺页 gap 警告。
分别进行实际书域15601–15603相邻三页隔离结构扫描，零错误警告、
三页issueCount均0；该检查仅是结构验收，旧依赖实际内核另如上述。
不修改旧结构冲突、前批依赖、共享入口或受限路径。
仅新增独立四本地文件，未commit/push。
