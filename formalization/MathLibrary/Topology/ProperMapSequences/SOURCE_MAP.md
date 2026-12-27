# 《点集拓扑》真映射的度量序列判据

固定教材对象：第177章命题177.4（第60–70行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、严格第二轮独立审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `2be5e79267db3bd290451b651be57d9b80317d49a227b1b851a013451fe950fd`；
原真映射定义、中心及完整命题第58–70行 SHA-256 `52da7c00f2dd2c83dc96958a7024fb016f3ed0154c5d19f019cd54e9bce0f155`；
命题第60–70行 SHA-256 `12758c6e675fb6b5936d8b279bf3148fb97055b1afe93afed4a43b0bdb9cde35`。

[Lean 模块](../ProperMapSequences.lean) 对应
[稳定锚 h-5a00738a2a9ac43d](../../../source-anchors/book-point-set-topology/17704-proper-map-sequences.md)。
独立书域页 `book-point-set-topology/17704`；不改变已有锚编号。

## 数学内容

固定 Mathlib 已有标准真映射紧逆像等价、余紧滤子等价、真度量中
固定中心距离将余紧滤子映于 atTop / 其拉回等式、闭有界集紧、
有界集包含于某闭球，全部直接复用；不重新证明这些标准结果。
未见固定 Mathlib 及本库有本具体全部序列的真映射 iff 判据，
且连续非真时实际逃离且全部像落在一个实际紧闭球中的序列见证。

- `nonproper_fixed_ball_sequence`：连续非真给紧K但实际逆像非紧；连续性和目标Hausdorff
  给该实际逆像闭，真度量中闭有界集紧故原逆像无界。
  对每个自然数 n 选原点 a_n 在逆像里且 dist(o,a_n)>n，否则逆像包含闭球反证无界。
  像全部在K中，K紧因此有界，使全部像落于一个固定闭球，并直接给出其真实紧性。
  比较自然数实嵌入趋于正无穷远，证明真实源距离序列 Tendsto atTop atTop；
  目标距离始终≤某固定R，假设趋于无穷远在R+1阈值处矛盾。
- `proper_preserves_escape`：真实原序列距离趋于无穷，通过已存在的
  comap_dist_left_atTop_eq_cocompact 及 tendsto_comap_iff 变成余紧滤子收敛，
  真映射的已知余紧滤子判据保持它，与已知目标距离趋于无穷远复合。
- `proper_iff_escaping_sequences`：真则上面的复合；若所有实际序列满足该条件却不真，
  实际固定闭球反例与假设矛盾，故真。
- `compact_preimages_iff_escaping_sequences`：明确由 Mathlib 标准紧逆像判据将 IsProperMap
  与真实全称紧逆像的表述对齐，准确匹配原文“真映射”的定义。

固定中心 o,p 为真实空间点，自动涵盖原非空假设。
4公开锚定即全部4显式命名新声明。本次只计命题177.4；
不重复计177.1或177.3标准结果，不声称其他对象完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.ProperMapSequences` 通过（1521 jobs），
3外部例：真实完整 IsProperMap iff、原紧逆像全称 iff、连续非真时实际原序列
严格距离下界 n 且全部像包含同一实际紧K及源趋无穷而目标不趋无穷。
4命名声明公理均实际标准三公理。共享 verify_sources.py 验证固定原文整文件、
片段、稳定锚和4条公开声明的实际公理；额外逐字比对固定原文/独审稿。
Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过。
新正式页 bookKey=book-point-set-topology、chapter=17704、issueCount=0，
一锚4声明BuildPassed零未知/漂移，独立prepare零错误/警告。
临时加入17702和17801同书域投影，实际出现17704（缺17703独立页）与17801
（跨章编号分组间距）两个chapter-gap警告、零错误；未改任何旧锚编号或共享配置。
自动依赖比较 unavailable，不声称依赖映射验证完成。
未修改教材、旧批、共享入口或配置。
