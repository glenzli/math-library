# #h-e31e0c79bb2a2011 矩形二次分式的两道习题

习题 #h-8154f0743b1243d3：设 $A=\begin{pmatrix}1&2\end{pmatrix}$、$B=\operatorname{diag}(1,2)$。求 $AB^{-1}A^*$，并确定哪些实数 $T$ 使块矩阵 $\begin{pmatrix}T&A\\A^*&B\end{pmatrix}$ 半正定。

解答 #h-f8f34795cce813e2（对应 @h-8154f0743b1243d3）：$B^{-1}=\operatorname{diag}(1,1/2)$，所以 $AB^{-1}A^*=[3]$。右下块 $B$ 正定，左上 Schur 补为 $[T-3]$，故整个块矩阵半正定恰当且仅当 $T\ge3$。取 $T=3$ 时块矩阵仍半正定，Schur 补为零。

习题 #h-a28e3b7826a1c06f：设 $A$ 为任意矩形复矩阵，$B$ 为与其列数相容的正定矩阵。证明 $AB^{-1}A^*$ 半正定且秩等于 $\operatorname{rank}A$，并给出平方根分解。

解答 #h-20e3666bcb1df0a4（对应 @h-a28e3b7826a1c06f）：取 $C=AB^{-1/2}$。有 $AB^{-1}A^*=CC^*$，所以半正定。又由二次型 $x^*CC^*x=\|C^*x\|^2$ 得 $\ker(CC^*)=\ker C^*$。标准 Gram 秩等式给 $\operatorname{rank}(CC^*)=\operatorname{rank}C$，右乘可逆矩阵 $B^{-1/2}$ 保持秩，因此 $\operatorname{rank}C=\operatorname{rank}A$。

原习题见 `books/linear-algebra/177_matrix_perspectives_and_joint_convexity.md` 的 `ch177-ex03` 与 `ch177-ex04`，分别对应同册 `SOLUTIONS.md` 中的 `ch177-ex03-answer` 与 `ch177-ex04-answer`。
