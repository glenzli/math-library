# 非阿基米德零序列空间的几何矩阵算子

Lean 的下标 i、j 对应教材的 i+1、j+1，矩阵算子由已验收的矩阵判据构造。当 0<ρ=‖π‖<1 时，首行首列给出精确范数 ρ²。对实际几何输入使用 Mathlib 几何级数求和值，得到各坐标的分式和输出范数 ρ³。任意输出都是几何向量的倍数，由该向量张成的子空间维数为一。对每个 N，首个舍弃行和首列取得 ρ^(N+2)，这也是输出截断的精确误差并随 N 趋零。

[第 06 编号页](../../../../source-anchors/book-msc-46-non-archimedean-banach-spaces/06-c0-geometric-rank-one.md#h-4094ca8de08ce604)对应第 67–74 行。第 82 行中间的截断误差公式保留辅助字节证据。精确行段、哈希与 Lean 声明见 [SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl)。
