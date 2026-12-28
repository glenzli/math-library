# 《点集拓扑》SIN 与相容双不变度量存在性的等价

固定教材对象：第193章定理193.3（第55–77行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核193–196章结果树
`084d74a79e7e64dd80d77ee0eb3a00630ffeca20` 与当前稿整文件逐字一致。
整文件 SHA-256 `4e3fbb5d554a53eedeb55f5c6af92657f3c07d32989cd6a02a6cb3fdb80074e5`，
定义与定理第7–77行 SHA-256 `8dd974f7afd31aaa181297d98402e835773bb981429294f63cf910c81a9154d3`，
完整定理55–77行 SHA-256 `d056fc5a34dcc16c7bca85371d3c634f32f18bf487164068e434f089905e1693`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-53bf12ce81967b8e](../../../source-anchors/book-point-set-topology/19303-sin-biinvariant-metrization.md)。

## 完整数学语义

[Lean模块](../SINBiinvariantMetrization.lean) 直接复用原
[193.2 SIN 定义及紧群结果](../CompactSINGroup.lean)，SHA-256
`d8ea07987dbcfe99e87457242e766665c05f744fb9fd9472747ebf531b002e7b`；
[193.1 必要性](../BiinvariantMetricSIN.lean)，SHA-256
`5a9a458d46573ded139829d0fc65ce6fcacbe2ee759fc21a5bb10dfe3a3c263e`。
两实际依赖及旧页字节匹配，不修改。

* 必要性直接使用已有193.1：相容双不变度量给原拓扑 SIN，单位元的邻域滤子可数生成。
  这里确切是单位元可数邻域基，不加强为全空间第二可数。
* 充分性采用与教材二进链构造不同而完整的证明，以避免重复Mathlib已有一般均匀空间
  度量化。由单位元邻域滤子可数生成，真实右均匀结构可数生成；使用
  `UniformSpace.metricSpace` 获得与真实右均匀结构相容的原始度量。
* `biDist` 取所有双侧平移后的原距离截断于1的上确界；实际有界且非负、分离、
  对称、三角不等式经真实证明，并以平移参数重标得 `biDist_left` 和 `biDist_right`。
* 相容性的关键是 `biDist_topology`：下界为未平移截断距离；反向由真实右均匀结构
  邻域的 comap 表达，以及 SIN 的共轭不变小邻域，所有双侧平移点对的原距离均小于
  ε/2，故整个上确界小于 ε。在原拓扑下精确给新距离的邻域判据，直接使用
  `MetricSpace.ofDistTopology` 构造真正相容 MetricSpace。
* `compatible_biinvariant_iff` 完整证明充要条件，存在的是实际 MetricSpace，
  其 TopologicalSpace 与给定拓扑相等且两侧距离均保持，不用“存在某种距离函数”
  替代真正度量。

1完整编号对象，1锚主定理与5公开支持（含3定义），6公开声明及10私有辅助。
3外部实际例验证充要两向及紧第一可数群的实际特例（后者非另一个编号对象）。
标准均匀空间度量化和已证必要性直接复用，未重复教材第27章所用一般度量化论证。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离1403 jobs构建成功（含2真实旧依赖）；3外部实义例通过，verify_sources.py
固定源与锚验收且实际重放6公开声明公理，10私有同源独立重放，均仅标准三公理。
Math Workspace 依赖完整 lean verify/capture/build/coverage/dependencies 成功；
3 matched/current/build-passed，5锚声明，0 unknown。联合扫描保留旧依赖原路径，
实际发现两旧页均在 __workspace__ 章号1，产生既存 duplicate-chapter 1错误与
chapter-gap 1警告（旧CompactSINGroup页 issueCount=2）；新19303正式
bookKey=book-point-set-topology、chapter=19303、issueCount=0。单独扫描新页
零错误警告，1匹配锚。旧页不改，不将既存结构错误误报为内核失败或宣称全局无错误。
193章的三个编号命题/定理均有各自完整证明（193.1、193.2既验，193.3本次）。
仅保留本地成果、不碰旧共享/受限路径，不提交推送。
