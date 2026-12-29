# 《数值分析》习题 11.1 及配对解

[Error.lean](Error.lean) 对应原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的习题 11.1 及原配对解答。[SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl) 保存题面和解答片段的哈希、稳定锚、实际 Lean 声明和公理依赖。

对实函数 $e^{\cos x}$ 使用全纯延拓，证明边界最大模 $e^{\cosh a}$ 在 $x=0$ 取到。将 $a=\log N$ 代入定理 11.2，可得题解的分式误差界和显式常数 $4e^{1/4}$。两条界都适用于任意实平移。
