# 第二章　从半正定约束读出一个最优值证书

第一章的标定例可以由平方和的下界直接验算。多条线性等式约束一张矩阵时，也可以把这些等式乘上合适的系数，得到任何可行点都必须尊重的下界。找系数本身形成另一道半定规划。原问题可行、最优值有限、找到同值证书、达到某个最优点，是四件需要分别核对的事。

## 2.1 乘子给出的间隙

设 $n\ge1$，$m\ge0$，给定 $C,A_1,\ldots,A_m\in\mathbb S^n$ 和 $b\in\mathbb R^m$。令 $\mathcal A:\mathbb S^n\to\mathbb R^m$ 满足 $(\mathcal A X)_i=\langle A_i,X\rangle$。它的伴随为 $\mathcal A^*y=\sum_i y_i A_i$，因为 $\langle\mathcal A^*y,X\rangle=y^{\mathsf T}\mathcal A X$。考虑一对问题

$$
\begin{aligned}
\text{原问题}\quad &\inf_X\ \langle C,X\rangle
  &&\text{使得 }\mathcal A X=b,\quad X\succeq0,\\
\text{对偶问题}\quad &\sup_y\ b^{\mathsf T}y
  &&\text{使得 } Z=C-\mathcal A^*y\succeq0.
\end{aligned}
$$

这里 $y\in\mathbb R^m$，$Z$ 由 $y$ 决定，称为**对偶松弛矩阵**。对任意一对可行点，有

$$
\langle C,X\rangle-b^{\mathsf T}y
 =\langle C-\mathcal A^*y,X\rangle
 =\langle Z,X\rangle\ge0.
$$

最后一步由命题 1.1 得到。这是**弱对偶**。若某对可行点使上式等于零，两点便分别达到各自的最优值。

**命题 2.1（互补条件）。** 对半正定 $X,Z$，$\langle Z,X\rangle=0$ 当且仅当 $ZX=0$。因此若原与对偶都达到同一个有限值，每对最优点都满足 $ZX=0$。

**证明。** 沿用命题 1.1 的谱展开，若迹内积为零，则每个 $\lambda_i>0$ 的项必须有 $q_i^{\mathsf T}Zq_i=0$。用 $Z$ 的谱分解再看这个二次式，可知这种 $q_i$ 只在 $Z$ 的零特征空间上有分量。因此 $Zq_i=0$，从而 $ZX=0$。反向对零矩阵取迹即可。$\square$

例如，要求 $X\in\mathbb S^2_+$ 的两个对角元都是 $1$，并最小化 $X_{12}$。此时 $C_{12}=C_{21}=1/2$、$C_{11}=C_{22}=0$。$y=(-1/2,-1/2)^{\mathsf T}$ 给出 $Z=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}\succeq0$，故任何原可行点的目标都至少为 $-1$。取 $X=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，原目标达到 $-1$，且 $ZX=0$。

## 2.2 严格可行怎样保证找到同值乘子

**定理 2.2（原问题的 Slater 条件）。** 假设存在 $X_0\succ0$ 满足 $\mathcal A X_0=b$，且原问题的下确界 $p_*$ 为有限实数。则存在对偶可行的 $y_*$，使 $b^{\mathsf T}y_*=p_*$。等式之间允许有线性依赖。

**证明。** 令 $E=\operatorname{ran}\mathcal A\subseteq\mathbb R^m$，在 $E\times\mathbb R$ 中考虑

$$
U=\{(\mathcal A X,\langle C,X\rangle+r):X\succ0,\ r>0\}.
$$

$U$ 非空且凸。线性映射 $(X,r)\mapsto(\mathcal A X,\langle C,X\rangle+r)$ 到 $E\times\mathbb R$ 满射，因为对第一分量可先选一个 $X$ 原像，第二分量再调 $r$。有限维满射线性映射把开集映为开集。确实，可择取一组基向量的原像构造连续线性右逆，所以充分小的输出扰动总能用充分小的输入扰动实现。正定锥是开集，因为正的最小特征值给二次式提供统一下界，对矩阵作足够小的扰动仍保持该下界为正。因此 $U$ 是开集。

点 $(b,p_*)$ 在 $U$ 外。若它在 $U$ 中，原像 $X$ 将是原问题可行点且 $\langle C,X\rangle=p_*-r<p_*$。对开凸集及其外一点可以取非零分离法向量。这里直接使用以下有限维论证。若给定点落在集合的闭包外，该点到闭包有最近点，存在性来自把寻找范围限制在一个闭球内。最近点 $q$ 与外点 $x$ 之间的向量 $q-x$ 给出分离，因从 $q$ 沿闭包中任意线段前进，平方距离的右导数都非负。若给定点 $x$ 在闭包中但在开集外，固定一个开集内点 $a$，取 $x_j=x+(x-a)/j$。每个 $x_j$ 都在闭包外。否则 $x$ 是 $a$ 与闭包点 $x_j$ 的严格凸组合，会落入开集。为看出后一句，把闭包点换成足够接近的内点，再微调 $a$ 使凸组合保持相同，开性保证微调后的点仍在集合内。令 $q_j$ 为 $x_j$ 到闭包的最近点，则 $\|q_j-x_j\|\le\|x-x_j\|$，所以 $q_j\to x$。取单位向量 $(q_j-x_j)/\|q_j-x_j\|$ 的一个收敛子列，其极限即为所求单位法向量。

用这个分离结论得到 $(\eta,\beta)\in E\times\mathbb R$，$(\eta,\beta)\ne0$，满足

$$
\eta^{\mathsf T}(\mathcal A X-b)+\beta(\langle C,X\rangle+r-p_*)\ge0
\qquad(X\succ0,\ r>0).
$$

让 $r$ 任意增大，得 $\beta\ge0$。若 $\beta=0$，对任意 $H\in\mathbb S^n$，$X_0+\varepsilon H$ 和 $X_0-\varepsilon H$ 在充分小的 $\varepsilon>0$ 时都正定。利用 $\mathcal A X_0=b$，分别代入得到 $\eta^{\mathsf T}\mathcal A H=0$。这说明 $\eta$ 与 $E$ 正交，而 $\eta$ 自身属于 $E$，矛盾。于是 $\beta>0$。

置 $y_*=-\eta/\beta$、$Z_*=C-\mathcal A^*y_*$。分离式给出

$$
\langle Z_*,X\rangle+r\ge p_*-b^{\mathsf T}y_*
\qquad(X\succ0,\ r>0).
$$

取 $X=I+\tau vv^{\mathsf T}$，固定 $r>0$，再令 $\tau\to\infty$，可见每个 $v$ 都满足 $v^{\mathsf T}Z_*v\ge0$。故 $Z_*\succeq0$。取 $X=\varepsilon I,\ r=\varepsilon$ 并令 $\varepsilon\downarrow0$，得到 $p_*\le b^{\mathsf T}y_*$。弱对偶给出反向不等式。$\square$

## 2.3 哪一边能达到端点

定理只要求原问题有正定可行点，其结论保证**对偶**达到。比如在 $\mathbb S^2_+$ 中固定 $X_{12}=1$，最小化 $X_{11}$。$\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 正定可行，$\begin{pmatrix}\varepsilon&1\\1&1/\varepsilon\end{pmatrix}$ 对每个 $\varepsilon>0$ 都可行，目标趋于零。若取 $X_{11}=0$，方向二次式迫使同一行的非对角元也为零，因此零没有被达到。而对偶乘子 $y=0$ 已给出同值下界。

若对偶还存在**正定**的松弛矩阵 $Z_0=C-\mathcal A^*y_0\succ0$，则任意原可行点满足

$$
\langle C,X\rangle-b^{\mathsf T}y_0
 \ge \delta\operatorname{tr}X
 \ge \delta\|X\|_{\mathrm F},
$$

其中 $\delta>0$ 是 $Z_0$ 的最小特征值，$\|X\|_{\mathrm F}$ 是 Frobenius 范数。第一步把 $Z_0-\delta I\succeq0$ 代入命题 1.1，第二步比较 $X$ 的非负特征值之和及其平方和开根。由此任何非空的原可行目标亚水平集都闭且有界，原目标在其中最小。若原、对偶两边都严格可行，弱对偶先给出有限下界，再结合定理 2.2 得到两边均达到且值相同。

## 练习

<div data-mb-exercise="sdp-02-ex01">

**习题 2.1。** 在 $\mathbb S^2_+$ 中最小化 $X_{22}$，满足 $X_{11}+2X_{22}=3,\ X_{12}=0$。写出两个乘子对应的松弛矩阵，并给出严格原可行点、严格对偶可行点及一对最优证书。

</div>

<div data-mb-exercise="sdp-02-ex02">

**习题 2.2。** 在 $\mathbb S^2_+$ 中令 $\operatorname{tr}X=1$、$2\operatorname{tr}X=2$，最小化 $2X_{11}+5X_{22}$。求原最优值及全部最优对偶乘子。说明定理 2.2 怎样适用于这个线性约束重复的例子。

</div>

<div data-mb-exercise="sdp-02-ex03">

**习题 2.3。** 在 $\mathbb S^2_+$ 中最小化 $X_{12}$，固定 $X_{11}=1,\ X_{22}=0$。求原最优值，证明对偶有相同的上确界，却没有达到它的乘子。

</div>

<div data-mb-exercise="sdp-02-ex04">

**习题 2.4。** 证明互补矩阵满足 $\operatorname{rank} X+\operatorname{rank} Z\le n$。在 $\mathbb S^2_+$ 中考虑 $\min\operatorname{tr}X$、约束 $\operatorname{tr}X=1$，给一对使秩不等式严格的最优点。

</div>

<div data-mb-exercise="sdp-02-ex05">

**习题 2.5。** 若有 $y$ 使 $\mathcal A^*y\succeq0$ 且 $b^{\mathsf T}y<0$，证明 $\mathcal A X=b,\ X\succeq0$ 不可行。用它检验 $X_{11}=X_{22}=1,\ X_{12}=2$。再判断不可行条件 $X_{11}=0,\ X_{12}=1$ 是否也有这种证书。

</div>
