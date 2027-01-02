# 第六十四章　谱相同的两个算子，为何对微小范数扰动可能完全不同

一般有界算子的谱未必能充分反映其预解范数随参数变化的性质。正规算子的预解范数由到谱的距离确定，但相同谱的非正规算子可能具有更大的预解范数。伪谱将谱点及预解范数超过给定阈值的点纳入同一集合。本章证明伪谱的预解、扰动和谱外近似特征向量刻画，以及它与谱、闭数值域之间的包含关系，并计算二阶幂零矩阵的精确伪谱。

## 64.1 三个相互关联的定义

令 $A$ 为非零复 Hilbert 空间上的有界算子，固定 $\varepsilon>0$。采用严格阈值定义
$$
 \sigma_\varepsilon(A)=
 \sigma(A)\cup\{z\notin\sigma(A):\|(zI-A)^{-1}\|>\varepsilon^{-1}\}.
 \tag{64.1}
$$
严格大于号与下面严格小于 $\varepsilon$ 的扰动量对应，单独将其中一侧改为非严格不等式会破坏这种对应。

**定理 64.1（伪谱的扰动等价）。**
$$
 \sigma_\varepsilon(A)=
 \bigcup_{\|E\|<\varepsilon}\sigma(A+E). \tag{64.2}
$$
若 $z\notin\sigma(A)$，那么以下三个条件等价：
$$
 \begin{aligned}
 &\|(zI-A)^{-1}\|>\varepsilon^{-1},\\
 &\text{存在单位向量 }x\text{ 使 }\|(zI-A)x\|<\varepsilon,\\
 &\text{存在秩至多一的 }E,\ \|E\|<\varepsilon,\
   \text{使 }z\text{ 是 }A+E\text{ 的特征值}.
 \end{aligned}
$$

**证明。** 首先假设 $z\notin\sigma(A)$，令 $R=(zI-A)^{-1}$。若 $\|R\|>\varepsilon^{-1}$，由算子范数的定义，存在单位向量 $y$ 满足 $\|Ry\|>\varepsilon^{-1}$。令 $x=Ry/\|Ry\|$，则 $\|x\|=1$，且 $\|(zI-A)x\|=1/\|Ry\|<\varepsilon$。反之，若存在这样的 $x$，由 $x=R(zI-A)x$ 得 $\|R\|\ge1/\|(zI-A)x\|>\varepsilon^{-1}$。

给定上述单位向量 $x$，定义 $Eu=\langle u,x\rangle(zI-A)x$（内积对第一变量线性），它是秩至多一的有界线性算子。由 $Ex=(zI-A)x$ 得 $(A+E)x=zx$，且由 Cauchy–Schwarz 及在 $x$ 处取值，$\|E\|=\|(zI-A)x\|<\varepsilon$。反之，若满足扰动条件的 $A+E$ 具有对应于 $z$ 的非零特征向量，先将该向量归一化为单位向量 $x$，再由 $(zI-A)x=Ex$ 得 $\|(zI-A)x\|\le\|E\|<\varepsilon$。

下面证明谱集合等式。若 $z\in\sigma(A)$，取 $E=0$ 即得该点属于右端集合；若该点属于伪谱但不属于原谱，由上述构造知其属于右端集合。反之，假设存在 $\|E\|<\varepsilon$ 使 $z\in\sigma(A+E)$。若 $z$ 已属于原谱，结论直接成立。否则若 $\|R\|\le\varepsilon^{-1}$，有 $\|ER\|<1$，从
$$
 zI-A-E=(I-ER)(zI-A)
$$
及 Neumann 级数知该算子可逆，矛盾。所以 $\|R\|>\varepsilon^{-1}$，得 (64.2)。证毕。

在无限维 Hilbert 空间，原谱的点未必都属于近似点谱。例如在 $\ell^2(\mathbb N_0)$ 上的单边移位 $Ve_j=e_{j+1}$，零属于谱（因 $V$ 不满射），但对每个单位向量 $x$ 有 $\|Vx\|=1$，所以零不是近似特征值。故上述三个条件的等价性只针对 $z\notin\sigma(A)$；原谱包含于定义的伪谱集合，扰动等价式仍对全部谱点成立。在有限维情形，每个谱点均有对应的单位特征向量，故近似特征向量描述可推广至整个伪谱。

## 64.2 正规算子的伪谱没有额外放大

**定理 64.2（正规算子的精确邻域公式）。** 若 $N$ 为有界正规算子，则
$$
 \sigma_\varepsilon(N)=
 \{z\in\mathbb C:\operatorname{dist}(z,\sigma(N))<\varepsilon\}.
$$

**证明。** 对谱外点，第六十一章的连续演算等距性给
$$
 \|(zI-N)^{-1}\|=
 \max_{\lambda\in\sigma(N)}\frac1{|z-\lambda|}
 =\frac1{\operatorname{dist}(z,\sigma(N))}.
$$
代入定义 (64.1) 即可刻画所有谱外点的归属条件，而谱点距离为零，满足两侧条件。证毕。

一般有界算子的伪谱包含其谱的开 $\varepsilon$ 邻域：若 $\lambda\in\sigma(A)$ 且 $|z-\lambda|<\varepsilon$，取 $E=(z-\lambda)I$ 即有 $z\in\sigma(A+E)$。对于非正规算子，该包含关系可能为严格包含。

**推论 64.3（数值域控制伪谱的外部范围）。** 对非零复 Hilbert 空间上的任意有界算子 $A$ 及 $\varepsilon>0$，
$$
 \sigma_\varepsilon(A)\subset
 \{z:\operatorname{dist}(z,\overline{W(A)})<\varepsilon\}.
$$

**证明。** 谱点都属于 $\overline{W(A)}$，距离为零。若 $\operatorname{dist}(z,\overline{W(A)})\ge\varepsilon>0$，则定理 63.4 给 $z\notin\sigma(A)$ 且 $\|(zI-A)^{-1}\|\le\varepsilon^{-1}$，故 $z$ 不属于严格定义的伪谱。证毕。

由此，伪谱包含谱的相应开邻域，并被包含于闭数值域的相应开邻域。两侧包含关系为伪谱提供几何界，但一般不能确定其精确形状。

## 64.3 二阶幂零矩阵的精确公式

**定理 64.4（二阶幂零矩阵的伪谱）。** 在配标准欧氏范数的 $\mathbb C^2$ 上，取
$$
 A_M=\begin{pmatrix}0&M\\0&0\end{pmatrix},\quad M>0.
$$
则 $\sigma(A_M)=\{0\}$，且对 $z\ne0$，
$$
 \|(zI-A_M)^{-1}\|
 =\frac{\sqrt{M^2+4|z|^2}+M}{2|z|^2}. \tag{64.3}
$$
因此
$$
 \sigma_\varepsilon(A_M)=\{z:|z|<\sqrt{\varepsilon(M+\varepsilon)}\}.
 \tag{64.4}
$$

**证明。** $A_M^2=0$，预解为
$$
 (zI-A_M)^{-1}=\frac1z I+\frac1{z^2}A_M.
$$
该预解算子为对角元相等的上三角矩阵。对于矩阵 $B=\begin{pmatrix}d&c\\0&d\end{pmatrix}$，记其两个奇异值为 $s_1\ge s_2\ge0$，则
$$
 s_1^2+s_2^2=2|d|^2+|c|^2,\qquad s_1s_2=|\det B|=|d|^2 .
$$
于是 $(s_1+s_2)^2=4|d|^2+|c|^2$、$(s_1-s_2)^2=|c|^2$，得
$$
 \|B\|=s_1=\tfrac12(\sqrt{4|d|^2+|c|^2}+|c|).
$$
代入 $d=1/z,c=M/z^2$ 得到 (64.3)。也可写出预解范数的倒数
$$
 \|(zI-A_M)^{-1}\|^{-1}=\frac{\sqrt{M^2+4|z|^2}-M}{2}.
$$
所以预解算子范数的倒数严格小于 $\varepsilon$ 当且仅当 $\sqrt{M^2+4|z|^2}<M+2\varepsilon$，两侧正数平方即为 $|z|^2<\varepsilon(M+\varepsilon)$。原点也符合该不等式，因此 (64.4) 成立。证毕。

算子 $A_M$ 与零算子具有相同的谱，但零算子的伪谱为半径 $\varepsilon$ 的圆盘，$A_M$ 在 $\varepsilon\downarrow0$ 时伪谱半径与 $\sqrt{M\varepsilon}$ 渐近等价。该例说明一般非正规算子的谱不能确定其预解范数，而伪谱可以区分具有相同谱的算子。

## 习题

<div data-mb-exercise="ch64-ex01">

**64.1** 若 $A=\operatorname{diag}(1,3i)$，求 $\varepsilon=1/2$ 时的伪谱，明确边界圆周是否包括在集合内。

</div>

<div data-mb-exercise="ch64-ex02">

**64.2** 对上一节矩阵取 $M=4,\varepsilon=1/4$，求其伪谱半径，并与零算子的同尺度半径比较。

</div>

<div data-mb-exercise="ch64-ex03">

**64.3** 若 $\|E\|<1/5$ 且 $A$ 正规，证明 $\sigma(A+E)$ 的任意点距 $\sigma(A)$ 严格小于 $1/5$。是否由此就能断言两谱的 Hausdorff 距离严格小于 $1/5$？

</div>

<div data-mb-exercise="ch64-ex04">

**64.4** 若 $W(A)$ 包含于半径为二的闭圆盘，给出包含 $\varepsilon=1/3$ 对应伪谱的一个圆盘。判断这一包含关系是否必然为等号。

</div>

<div data-mb-exercise="ch64-ex05">

**64.5** 对一般有界算子 $A$、谱外点 $z$，证明 $\|(zI-A)^{-1}\|\ge1/\operatorname{dist}(z,\sigma(A))$，并解释为何正规算子恰达到等号。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
