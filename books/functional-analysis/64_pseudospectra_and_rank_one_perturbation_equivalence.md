# 第六十四章　谱相同的两个算子，为何对微小范数扰动可能完全不同

上一章证明一般有界算子的数值域为凸集，并且给出数值域外的预解范数上界。若一个算子正规，其预解范数完全由观察点到谱的距离所决定；而某个具有相同谱的非正规算子，其预解却可能大得多。为了刻画这种差异，可以用一个正误差尺度，把谱和预解很大的点合并为伪谱。它并非重新定义特征值，而是记录一个算子的谱在允许范数扰动下可能变化到的点集。本章证明伪谱的预解、范数扰动及（谱外）近似特征向量三个等价描述，再精确计算最简单的非正规二阶 Jordan 型矩阵。

## 64.1 三个相互关联的定义

令 $A$ 为复 Hilbert 空间上的有界算子，固定 $\varepsilon>0$。采用严格阈值定义
$$
 \sigma_\varepsilon(A)=
 \sigma(A)\cup\{z\notin\sigma(A):\|(zI-A)^{-1}\|>\varepsilon^{-1}\}.
 \tag{64.1}
$$
严格大于号与下面严格小于 $\varepsilon$ 的扰动量对应，不能任意将两个阈值的一侧单独改成等号。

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

**证明。** 首先假设 $z\notin\sigma(A)$，令 $R=(zI-A)^{-1}$。若 $\|R\|>\varepsilon^{-1}$，按算子范数的上确界定义可取单位向量 $y$ 满足 $\|Ry\|>\varepsilon^{-1}$。令 $x=Ry/\|Ry\|$，则 $\|x\|=1$，且 $\|(zI-A)x\|=1/\|Ry\|<\varepsilon$。反过来若有这样的 $x$，由 $x=R(zI-A)x$ 得 $\|R\|\ge1/\|(zI-A)x\|>\varepsilon^{-1}$。

给定上述 $x$，构造秩一（或零）算子 $Eu=\langle u,x\rangle(zI-A)x$，内积按对第一个变量线性约定。于是 $Ex=(zI-A)x$，故 $(A+E)x=zx$，且 $\|E\|=\|(zI-A)x\|<\varepsilon$。若有这样的扰动特征向量，反向直接由 $(zI-A)x=Ex$ 给近似特征向量条件。

再推广到谱包含式。若 $z\in\sigma(A)$，取 $E=0$ 即包含于右侧；若在伪谱但不在原谱，上述构造给右侧包含。反过来假设某 $\|E\|<\varepsilon$ 使 $z\in\sigma(A+E)$。若 $z$ 已在原谱无须证明。否则若 $\|R\|\le\varepsilon^{-1}$，有 $\|ER\|<1$，从
$$
 zI-A-E=(I-ER)(zI-A)
$$
和 Neumann 级数得该算子可逆，矛盾。所以 $\|R\|>\varepsilon^{-1}$，得 (64.2)。证毕。

在无限维 Hilbert 空间，原谱内某些点可能不是近似特征值（例如属于残余谱）。因此本章精确的三重等价针对 $z$ 在原谱之外；原谱自身直接被纳入伪谱集合，扰动等价仍然完全成立。在有限维空间每个谱点均有真正的特征向量，所以近似特征向量表述可以覆盖整个伪谱。

## 64.2 正规算子的伪谱没有额外放大

**定理 64.2（正规算子的精确邻域公式）。** 若 $N$ 为有界正规算子，则
$$
 \sigma_\varepsilon(N)=
 \{z\in\mathbb C:\operatorname{dist}(z,\sigma(N))<\varepsilon\}.
$$

**证明。** 对谱外点，上一章的连续演算等距性给
$$
 \|(zI-N)^{-1}\|=
 \max_{\lambda\in\sigma(N)}\frac1{|z-\lambda|}
 =\frac1{\operatorname{dist}(z,\sigma(N))}.
$$
代入定义 (64.1) 得所有谱外点的等价条件，而谱点距离为零，本就在两边。证毕。

对于普通有界算子，至少包含其谱的同样严格 $\varepsilon$ 邻域：若 $\lambda\in\sigma(A)$ 且 $|z-\lambda|<\varepsilon$，取 $E=(z-\lambda)I$ 即有 $z\in\sigma(A+E)$。但额外的非正规结构可能令伪谱大得多。

**推论 64.3（数值域控制所有伪谱的外部范围）。** 对任意有界算子 $A$，
$$
 \sigma_\varepsilon(A)\subset
 \{z:\operatorname{dist}(z,\overline{W(A)})<\varepsilon\}.
$$

**证明。** 谱点都属于 $\overline{W(A)}$，距离为零。若 $\operatorname{dist}(z,\overline{W(A)})\ge\varepsilon>0$，则定理 63.4 给 $z\notin\sigma(A)$ 且 $\|(zI-A)^{-1}\|\le\varepsilon^{-1}$，故 $z$ 不属于严格定义的伪谱。证毕。

伪谱因此位于谱的严格邻域和闭数值域的严格邻域之间。两种几何集合提供不同精度的信息：第一种总是下界，第二种总是上界，但都未必与实际伪谱重合。

## 64.3 二阶幂零矩阵的精确公式

**定理 64.4（相同点谱、不同伪谱尺度的二阶例子）。** 取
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
它是两个对角元素相同的上三角矩阵。一般矩阵 $B=\begin{pmatrix}d&c\\0&d\end{pmatrix}$ 的两个奇异值若记为 $s_1\ge s_2\ge0$，则
$$
 s_1^2+s_2^2=2|d|^2+|c|^2,\qquad s_1s_2=|\det B|=|d|^2 .
$$
于是 $(s_1+s_2)^2=4|d|^2+|c|^2$、$(s_1-s_2)^2=|c|^2$，得
$$
 \|B\|=s_1=\tfrac12(\sqrt{4|d|^2+|c|^2}+|c|).
$$
代入 $d=1/z,c=M/z^2$ 即得 (64.3)。也可将逆范数写为
$$
 \|(zI-A_M)^{-1}\|^{-1}=\frac{\sqrt{M^2+4|z|^2}-M}{2}.
$$
所以逆范数严格小于 $\varepsilon$ 当且仅当 $\sqrt{M^2+4|z|^2}<M+2\varepsilon$，两侧正数平方即为 $|z|^2<\varepsilon(M+\varepsilon)$。原点也符合该不等式，因此 (64.4) 成立。证毕。

相比零算子，$A_M$ 与它的谱完全相同，但零算子的伪谱为半径 $\varepsilon$ 的圆盘，$A_M$ 在 $\varepsilon\downarrow0$ 时半径按 $\sqrt{M\varepsilon}$ 缩小。这是精确的抽象算子扰动现象，不应仅以谱的位置衡量一般非正规算子的预解范数。反向也不能仅因某一个矩阵的伪谱很大，就断言所有具有相同谱或相同范数的矩阵都如此；非正规结构是决定因素之一。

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

**64.4** 若 $W(A)$ 包含于半径为二的闭圆盘，给出 $\varepsilon=1/3$ 的伪谱包含的一个圆盘上界。是否能仅凭数值域上界断言伪谱等于该圆盘？

</div>

<div data-mb-exercise="ch64-ex05">

**64.5** 对一般有界算子 $A$、谱外点 $z$，证明 $\|(zI-A)^{-1}\|\ge1/\operatorname{dist}(z,\sigma(A))$，并解释为何正规算子恰达到等号。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
