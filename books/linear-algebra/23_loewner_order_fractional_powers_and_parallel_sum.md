# 第二十三章　矩阵的大小能开平方，却不一定能平方

Löwner 序按全部向量上的二次型取值比较实对称矩阵，并非仅比较特征值的大小。本章研究正定矩阵求逆的反序性、半正定矩阵分数幂的序单调性，以及半正定矩阵并联和的变分刻画。

## 23.1　用二次型比较，不用逐项比较

对实对称矩阵定义 $A\preceq B$ 为 $x^TAx\le x^TBx$ 对每个 $x$ 成立。写 $A\prec B$ 表示差 $B-A$ 正定，即每个非零 $x$ 都严格不等。这是 Löwner 序；若 $S$ 可逆，则 $A\preceq B$ 当且仅当 $S^T A S\preceq S^T B S$，因为 $Sx$ 遍历全空间。即使 $S$ 不可逆，从原不等式到合同变换后不等式的蕴含也总成立。

**命题 23.1（逆矩阵反序）。** 若 $0\prec A\preceq B$，则 $B^{-1}\preceq A^{-1}$；若原不等式严格，结论也严格。

**证明。** 令 $C=A^{-1/2}BA^{-1/2}\succeq I$。谱定理给它的各特征值不小于一，因此 $C^{-1}\preceq I$；若原来严格，则全部特征值大于一，逆后严格。结合 $B^{-1}=A^{-1/2}C^{-1}A^{-1/2}$ 作合同，即得结论。该证明未要求 $A$ 与 $B$ 可以同时对角化。

**例 23.2（平方不保序）。** 取正定矩阵
$$
A=\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad B=\begin{pmatrix}3&1\\1&2\end{pmatrix}.
$$
则 $B-A$ 是全一矩阵，半正定；但 $B^2-A^2=\begin{pmatrix}6&5\\5&4\end{pmatrix}$ 的行列式为 $-1$，不是半正定。因此标量平方函数在正半轴上单调递增，并不推出矩阵平方在正定锥上保 Löwner 序。

## 23.2　为什么零到一次之间的幂保序

**定理 23.3（分数幂的序单调性）。** 设 $0\preceq A\preceq B$，$0<p<1$。则 $A^p\preceq B^p$，其中幂按谱定义，把零特征值的幂记作零。具体地，
$$
A^p=c_p\int_0^\infty t^{p-1}A(tI+A)^{-1}\,dt,\qquad
c_p=\left(\int_0^\infty\frac{u^{p-1}}{1+u}\,du\right)^{-1}>0 . \tag{23.1}
$$

**证明。** 对一个正特征值 $a$，变量代换 $t=au$，得到积分恰为 $a^p/c_p$；对零特征值，各正 $t$ 上被积量为零。矩阵积分关于算子范数收敛：$\|A(tI+A)^{-1}\|\le \min(1,\|A\|/t)$，因此 $t$ 在零附近由 $t^{p-1}$ 控制，在无穷大附近由 $t^{p-2}$ 控制。按正交谱分解对每个特征值积分即证 (23.1)。

每个 $t>0$，由逆矩阵反序，
$$
A(tI+A)^{-1}=I-t(tI+A)^{-1}
\preceq I-t(tI+B)^{-1}=B(tI+B)^{-1}.
$$
乘非负权重再积分就得保序。$p=1/2$ 的常数为 $1/\pi$，因为令 $u=v^2$ 得分母积分为 $2\int_0^\infty(1+v^2)^{-1}dv=\pi$。若两矩阵可交换，可在共同正交特征基下逐项比较单调标量函数的取值；上述积分证明无需假定两矩阵可交换。

## 23.3　在两个机制之间分摊同一向量

**定理 23.4（并联和的最小代价）。** 给定 $A,B\succeq0$，记 $U=A+B$，以 $U^\dagger$ 表示 [第九章](09_least_squares_and_pseudoinverse.md)的 Moore–Penrose 广义逆。定义
$$
A:B=A U^\dagger B,\qquad
x^T(A:B)x=\min_{y+z=x}\{y^TAy+z^TBz\}. \tag{23.2}
$$
上式第二个等号成立，尤其 $A:B$ 对称半正定且两变量对称，在每个变量上保序。若 $A,B\succ0$，它就是 $(A^{-1}+B^{-1})^{-1}$。而对于可能奇异的输入，
$$
\ker(A:B)=\ker A+\ker B,\qquad
\operatorname{Ran}(A:B)=\operatorname{Ran}A\cap\operatorname{Ran}B . \tag{23.3}
$$

**证明。** 令 $z=x-y$，目标二次型为 $y^T U y-2y^T Bx+x^T Bx$。因为正半定二次型为零当且仅当对应矩阵把该向量变成零，所以 $\ker U=\ker A\cap\ker B$。于是 $Bx$ 与 $\ker U$ 正交，$Uy=Bx$ 有解，例如 $y_0=U^\dagger Bx$。代入 $y=y_0+h$，目标值的增量为 $h^T U h\ge0$，因此最小值为 $x^T(B-BU^\dagger B)x$。由第九章的广义逆投影公式，$U^\dagger U$ 为到 $(\ker U)^\perp$ 的正交投影。因为 $\ker U\subseteq\ker B$，故 $B(I-U^\dagger U)=0$，即 $BU^\dagger U=B$；于是矩阵 $B-BU^\dagger B=BU^\dagger A$；左边对称，右边取转置即为 $AU^\dagger B$。由最小值表示可直接推出非负性、交换 $y,z$ 的对称性和两变量的单调性。若两个矩阵均正定，则 $B^{-1}UA^{-1}=A^{-1}+B^{-1}$，求逆得到 $AU^{-1}B$。最后，最小值为零当且仅当能将 $x$ 分成两个分别位于 $\ker A,\ker B$ 的向量，故得核；对称矩阵的值域是核的正交补，再取正交补得到值域式。

该运算即 [Anderson 与 Duffin 的矩阵并联和](https://doi.org/10.1016/0022-247X(69)90200-5)。其调和平均是 $2(A:B)$，因而两个相等的正定矩阵 $A=B$ 的调和平均等于 $A$，而非 $A/2$。即使两个半正定矩阵均非零，若其值域交为零空间，并联和仍为零矩阵；该充要条件由 (23.3) 给出。

## 习题

<div data-mb-exercise="ch23-ex01">

**习题 23.1。** 在例 23.2 的 $A,B$ 上都加 $\varepsilon I$，其中 $\varepsilon\ge0$。证明差仍半正定，但平方差行列式始终为 $-1$；在 $\varepsilon=0$ 直接给一个方向验证负二次型。

</div>

<div data-mb-exercise="ch23-ex02">

**习题 23.2。** 设 $0\preceq A\prec B$、$0<p<1$。用积分证明 $A^p\prec B^p$，并说明把严格序换回非严格序时为何不能一般仍得严格结论。

</div>

<div data-mb-exercise="ch23-ex03">

**习题 23.3。** 取 $A=\operatorname{diag}(2,1)$、$B=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。求 $A:B$；再对 $x=(1,2)^T$ 算最优分拆 $y+z=x$ 与最小代价，核对两个答案。

</div>

<div data-mb-exercise="ch23-ex04">

**习题 23.4。** 取 $A=\operatorname{diag}(1,0)$、$B=\begin{pmatrix}1&1\\1&1\end{pmatrix}$，直接对任意 $x$ 构造一个零代价分拆，结合值域交集解释为什么 $A:B=0$。

</div>

<div data-mb-exercise="ch23-ex05">

**习题 23.5。** 设 $A,B$ 可能奇异，令 $A_\varepsilon=A+\varepsilon I,\ B_\varepsilon=B+\varepsilon I$。由最小代价公式证明 $A_\varepsilon:B_\varepsilon$ 在 $\varepsilon\downarrow0$ 时趋于 $A:B$，并给一个对所有单位向量统一的线性误差界。可用 $y_0=(A+B)^\dagger Bx$。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
