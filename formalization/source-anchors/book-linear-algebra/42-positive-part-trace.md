# #h-676059dfd95db53d 正部迹的变分、凸性与单调性

教材来源为《线性代数》修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 第173章第106–119行。令 $A$ 为 Hermitian 矩阵，$A_+$ 是在同一正交特征基上将每个特征值 $\lambda$ 换成 $\max(\lambda,0)$ 得到的矩阵。

命题 #h-2da7fa380fc2f2ed（正部迹的变分、凸性与单调性）。$\operatorname{tr}(A_+)$ 是所有 $0\preceq Q\preceq I$ 的实迹 $\operatorname{tr}(QA)$ 的最大值，并由正谱子空间的投影达到。函数 $A\mapsto\operatorname{tr}(A_+)$ 在 Hermitian 矩阵上凸，并且关于 Löwner 序单调。

证明半正定矩阵 $P,B$ 的乘积满足 $\operatorname{tr}(PB)=\operatorname{tr}(P^{1/2}BP^{1/2})\ge0$。由 $A\preceq A_+$ 与 $0\preceq Q\preceq I$，先将 $\operatorname{tr}(QA)$ 与 $\operatorname{tr}(QA_+)$ 比较，再将后者与 $\operatorname{tr}(A_+)$ 比较。取 $Q$ 为在正特征值方向等于一、其余方向为零的谱投影，则 $QA=A_+$，上界达到。若 $A\preceq B$，将 $A$ 的最优 $Q$ 代入 $B$ 的变分式即得单调性。同样，对凸组合选其最优 $Q$ 后分别比较两项，即得凸性。
