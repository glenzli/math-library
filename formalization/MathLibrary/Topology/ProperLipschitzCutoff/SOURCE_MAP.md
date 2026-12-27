# 《点集拓扑》真度量的显式紧支 Lipschitz 截断

固定教材对象：第178章命题178.1（第23–31行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定源整文件 SHA-256 `34c2807fc75ad6f82c5b40d50cad2d07a1edc91f26f810a20b3ee1a7a4c78329`。
严格第二轮独立审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）和当前稿源整文件 SHA-256 `62198d79ca93927881e7f31a31ed3da079f11f950acee864148d1d46ea9075a0`。
差异仅稍后的178.3第47行增加一般非空度量假设，和第52行增加下确界非取到示例及
真度量取到的补充证明；不涉及本命题。
当前选取的固定原文和独审稿第7–33行（178.1定义、性质、命题及旁注）逐字相同，
SHA-256 `e282135938f36c5440dceff89f7926c1ba4616cbd81f9ba5ef3733a98015dd10`；
命题第23–31行 SHA-256 `c8384a4a010394a6dd28da6e7575f887feacd7764547842965d84e3b9f713c4f`。
本次仅处理完全相同的明确已审第一节，不触后面修改的数学内容。

[Lean 模块](../ProperLipschitzCutoff.lean) 对应
[稳定锚 h-8e25f96b91ebfd19](../../../source-anchors/book-point-set-topology/17801-proper-lipschitz-cutoff.md)。
独立书域页 `book-point-set-topology/17801`；未修改早前章节的源锚或配置。

## 数学内容

Mathlib 已有1-Lipschitz infDist、非负性及原集上距离为零、max 常数保 Lipschitz、
真度量空间紧集闭膨胀紧，以及紧集有包含于指定开邻域的严格正尺度闭膨胀。
本次直接复用这些标准结果，不重复证明它们。
未见固定 Mathlib 或本库有此明确原式并给出精确斜率、值域、真实拓扑支集及
任选开邻域内选尺度的组合命题。
`cutoff` 实际定义为 max(0,1-infDist x C/δ)，不是任意存在函数。

- `cutoff_readings`：真实距离非负及 δ>0 得值域 [0,1]；在原集合上 infDist=0 故 u=1。
  由 infDist 1-Lipschitz 的单侧不等式除以正 δ，给实际 1-infDist/δ 的斜率上界；
  Mathlib 的 const_max 保持此常数。Real.toNNReal(1/δ) 因 δ>0 确为该实际非负倒数。
- `cutoff_support`：若非零则 infDist<δ，闭邻域包含实际非零集合，闭包极小性给实际
  拓扑支集包含。非空 C 时 infEDist 有限，实际 infDist≤δ 的集合与真实 cthickening 相等；
  复用 Mathlib 紧集闭膨胀在真度量空间紧，支集为闭子集，得真实 HasCompactSupport。
- `cutoff_support_inside`：通过 Mathlib 已有紧集闭膨胀包含于给定开集的严格
  正半径存在性，选 δ>0，把整个闭距离邻域及实际支集放入开集 U；
  保留非负、≤1、在 C 上取1及明确倒数 Lipschitz 上界。

紧支陈述都要求 C 非空。空集合时原教材另取零函数的旁注不使用原公式；
本次不额外计成证明。只计命题178.1一个编号对象，
3公开锚定及1支持定义1私有证明，共5显式命名新声明。
不声称178.2、178.3、178.4完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.ProperLipschitzCutoff` 通过（1649 jobs），
三个外部例通过（原式精确斜率、具体紧支和真实拓扑支集包含、任给开集内存在
符合原集取1的实际紧支 Lipschitz 函数）。5命名声明实际公理均仅标准三公理。
共享 verify_sources.py 校验固定原文整文件、片段、稳定锚及3公开声明真实公理，
另逐字比对固定源和独审稿的实际相关范围。
Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过。
独立正式页 bookKey=book-point-set-topology、chapter=17801、issueCount=0，
一锚3公开声明BuildPassed、零未知/漂移，prepare零错误/警告。
临时加入前17503页作书域相邻投影实际出现跨章编号分组间距 chapter-gap 一警告，
零错误，未修改旧编号或共享配置。自动依赖比较 unavailable，未宣称依赖映射验证完成。
未改原教材、旧批、共享入口或配置。
