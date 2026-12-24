# 第二十三章　矩阵的大小能开平方，却不一定能平方

两张正定二次型都能用来度量代价。说第一张小于第二张，意思是沿每一个方向代价都小，而不只是它的特征值分别较小。上一章研究矩阵开方对扰动的响应；这里问一个不同的问题：如果代价整体增加，开根以后还会整体增加吗？回答这个问题需要把逆矩阵的比较、分数幂的积分以及两种代价分摊后的最小值放在一起。

## 23.1　用二次型比较，不用逐项比较

对实对称矩阵定义 $A\preceq B$ 为 $x^TAx\le x^TBx$ 对每个 $x$ 成立。写 $A\prec B$ 表示差 $B-A$ 正定，即每个非零 $x$ 都严格不等。这是 Löwner 序；若 $S$ 可逆，则 $A\preceq B$ 当且仅当 $S^T A S\preceq S^T B S$，因为 $Sx$ 遍历全空间。即使 $S$ 不可逆，往右的蕴含也总成立。

**命题 23.1（逆矩阵反序）。** 若 $0\prec A\preceq B$，则 $B^{-1}\preceq A^{-1}$；若原不等式严格，结论也严格。

**证明。** 令 $C=A^{-1/2}BA^{-1/2}\succeq I$。谱定理给它的各特征值不小于一，因此 $C^{-1}\preceq I$；若原来严格，则全部特征值大于一，逆后严格。再用 $B^{-1}=A^{-1/2}C^{-1}A^{-1/2}$ 作合同，即得结论。这一证明没有把 $A$ 与 $B$ 当作可同时对角化的矩阵。

**例 23.2（平方不保序）。** 取正定矩阵
$$
A=\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad B=\begin{pmatrix}3&1\\1&2\end{pmatrix}.
$$
则 $B-A$ 是全一矩阵，半正定；但 $B^2-A^2=\begin{pmatrix}6&5\\5&4\end{pmatrix}$ 的行列式为 $-1$，不是半正定。因而“每个正数上平方是增函数”不等于“每个正定矩阵上按二次型顺序平方仍增”。

## 23.2　为什么零到一次之间的幂保序

**定理 23.3（分数幂的序单调性）。** 设 $0\preceq A\preceq B$，$0<p<1$。则 $A^p\preceq B^p$，其中幂按谱定义，把零特征值的幂记作零。具体地，
$$
A^p=c_p\int_0^\infty t^{p-1}A(tI+A)^{-1}\,dt,\qquad
c_p=\left(\int_0^\infty\frac{u^{p-1}}{1+u}\,du\right)^{-1}>0 . \tag{23.1}
$$

**证明。** 对一个正特征值 $a$，换元 $t=au$，得到积分恰为 $a^p/c_p$；对零特征值，各正 $t$ 上被积量为零。矩阵积分在范数意义下收敛：$\|A(tI+A)^{-1}\|\le \min(1,\|A\|/t)$，因此 $t$ 在零附近按 $t^{p-1}$ 控制，在无穷大附近按 $t^{p-2}$ 控制。对角化后逐个特征值积分即证 (23.1)。

每个 $t>0$，由逆矩阵反序，
$$
A(tI+A)^{-1}=I-t(tI+A)^{-1}
\preceq I-t(tI+B)^{-1}=B(tI+B)^{-1}.
$$
乘非负权重再积分就得保序。$p=1/2$ 的常数为 $1/\pi$，因为令 $u=v^2$ 得分母积分为 $2\int_0^\infty(1+v^2)^{-1}dv=\pi$。若两矩阵可交换，单调点态函数可直接逐对角项比较；此处的积分避免了对一般矩阵偷用这个前提。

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

**证明。** 令 $z=x-y$，目标写成 $y^T U y-2y^T Bx+x^T Bx$。因为正半定二次型为零当且仅当对应矩阵把该向量变成零，所以 $\ker U=\ker A\cap\ker B$。于是 $Bx$ 与 $\ker U$ 正交，$Uy=Bx$ 有解，例如 $y_0=U^\dagger Bx$。将 $y=y_0+h$ 代回，只额外加上 $h^T U h\ge0$，因此最小值为 $x^T(B-BU^\dagger B)x$。由于 $BU^\dagger U=B$，矩阵 $B-BU^\dagger B=BU^\dagger A$；左边对称，右边取转置即为 $AU^\dagger B$。最小值表达还直接给非负性、交换 $y,z$ 的对称性和两变量的单调性。若两输入正定，则 $B^{-1}UA^{-1}=A^{-1}+B^{-1}$，求逆得到 $AU^{-1}B$。最后，最小值为零恰能把 $x$ 分成两个分别位于 $\ker A,\ker B$ 的向量，故得核；对称矩阵的值域是核的正交补，再取正交补得到值域式。

这也是 [Anderson 与 Duffin 的矩阵并联和](https://doi.org/10.1016/0022-247X(69)90200-5)。其调和平均是 $2(A:B)$，因而相等的正定输入 $A=B$ 会回到 $A$，而不是只回到 $A/2$。当两张半正定二次型各自不为零却在完全不同的方向惩罚时，并起来反而可能没有任何正代价；(23.3) 正好给出了何时会发生。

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

**习题 23.4。** 取 $A=\operatorname{diag}(1,0)$、$B=\begin{pmatrix}1&1\\1&1\end{pmatrix}$，直接对任意 $x$ 构造一个零代价分拆，再用值域交集解释为什么 $A:B=0$。

</div>

<div data-mb-exercise="ch23-ex05">

**习题 23.5。** 设 $A,B$ 可能奇异，令 $A_\varepsilon=A+\varepsilon I,\ B_\varepsilon=B+\varepsilon I$。由最小代价公式证明 $A_\varepsilon:B_\varepsilon$ 在 $\varepsilon\downarrow0$ 时趋于 $A:B$，并给一个对所有单位向量统一的线性误差界。可用 $y_0=(A+B)^\dagger Bx$。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
