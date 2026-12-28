# 《点集拓扑》紧穷竭上显式紧开级数度量

固定教材对象为第165章定理165.2（第53–72行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `f540c718e859b2baa030fb2c5ade48dd22a5a0fc02d5a45767b0b095f33a897a`；
原穷竭设定及完整定理44–72行 SHA-256
`19ebca949af7d1242eebe928a1ae2e3d733ae5bea3c9dac2f5eb2852bf8a0fa4`；
原定理与证明53–72行 SHA-256
`407382e110f7523d96dcb79c88599049bf36da3d45fbae439ce5d8fa4d42ab4b`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-e53b459337be7466](../../../source-anchors/book-point-set-topology/16502-compact-open-series-metric.md)。

## 完整数学语义

[Lean模块](../CompactOpenSeriesMetric.lean) 真实复用已独立核验释放的
[原165.1紧集上确界读数及紧开邻域基](../CompactOpenUniformNeighborhood.lean)，
精确SHA-256 `d411c170cbd74c4d3bacd52dd947478960c61781e3c671ef607b9cecd1904c84`，
实际依赖原稳定锚 h-372fb5916b7bbe72，一并隔离编译。

给真实 Mathlib `CompactExhaustion X`（每层紧、内部递增、全覆盖；每个紧集
包含于某一层），采用原教材的级数
`seriesDist K f g = ∑' n : ℕ, (1/2)^(n+1) * min 1 (compactReadout (K n) f g)`。
从0开始计数，所以权重与教材从1计数完全相同。不以任意相容度量代替原指定级数。
由紧穷竭作为参数可去掉其他不必要的 X 非空、局部紧等假设，且允许初始空层。

1. 用可和权重控制实际非负项，证明可和、每项不超过总和、非负、自距零、
   对称、三角与分离。最后利用各层覆盖原空间且读数零当且仅当限制逐点相同。
2. `compactReadout_lt_of_seriesDist_lt` 对每个包含于一层的实际紧集，
   给出严格量化下控制：若级数距离小于对应权重乘截断阈值，
   紧集读数小于原正阈值。
3. 用原165.1邻域基完全刻画紧开拓扑的滤子收敛，并用可和权重支配和
   Mathlib已有Tannery定理给出反向级数距离趋零。此为原文尾项估计的等价
   完整证明，不重复一般级数理论，不假设序列唯一。
4. 真正 `MetricSpace.ofDistTopology` 接受已证明三角、对称、分离与
   原拓扑开集等价，构成实际 `seriesMetric`。主定理 `seriesMetric_spec`
   给真实拓扑等式及距离公式等式（均定义性成立）。
5. `seriesMetric_tendsto_iff` 证明在这个真实度量拓扑下，任意滤子收敛当且仅当
   每个实际紧集的所有读数趋零，特别涵盖教材的序列命题。

Mathlib已有一般可度量均匀结构理论，但未找到本教材指定级数的直接精确声明；
这里只证明该具体公式及其性质，不重复原165.1或一般度量化。
1完整独立编号对象、2主锚声明、11公开支持（含2定义）、4私有辅助，共13公开。
第165.3的同一度量完备性尚是另一编号对象，本次不提前计。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离实际1797 jobs构建通过，未见源码警告；四外部实义例验证实际MetricSpace
与原拓扑及指定级数等式、序列收敛、定量紧集控制、真实 C(ℝ,ℝ) 紧穷竭实例。
verify_sources.py 核验精确源码、锚及13公开声明真实公理回放，
另4私有辅助同源回放，全部仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过，
2匹配/current/build-passed（含前依赖），3锚声明、0未知/漂移。
正式书域16501和16502联合零结构错误警告，两页 issueCount=0。
不修改旧依赖页和模块，不调整共享配置或保护范围。

仅新增四独立本地工件，未提交推送。
