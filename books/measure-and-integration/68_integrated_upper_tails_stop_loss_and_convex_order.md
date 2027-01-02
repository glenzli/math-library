# 第六十八章　上尾积分、止损变换与凸序

凸序通过对所有凸函数的期望比较，刻画具有相同均值的实随机变量之间的分布比较。利用固定概率约束下的最大积分（上尾积分）与正部函数的积分（止损变换）的对偶关系，可建立凸序判据。本章考虑有界实随机变量，所得判据也包含有限向量的主序关系。

## 68.1 上尾积分与止损变换

设 $X$ 为某个概率空间上的有界实随机变量，沿用上一章的松弛质量选取，定义

$$
S_X(a)=\sup_{\substack{0\le\theta\le1\\\mathbb E\theta=a}}\mathbb E(\theta X),
\qquad 0\le a\le1.
$$

记 $\|X\|_\infty\le B$。则 $S_X(0)=0$、$S_X(1)=\mathbb EX$，上一章的对偶公式表明 $S_X$ 为凹函数（关于 $a$ 的仿射函数的下确界）。该公式在端点也成立：取 $t=B$ 时 $\mathbb E(X-t)_+=0$，取 $t=-B$ 时 $t+\mathbb E(X-t)_+=\mathbb EX$，并且对所有 $t$，对偶目标函数值均不小于相应端点的最优值。

进一步，每个 $a\in[0,1]$ 可在 $t\in[-B,B]$ 中取到最优阈值（在内部由 $X$ 的几乎处处有界性及 67.1 中的阈值构造，端点如上）。所以分别在两个最优阈值处比较相应的对偶目标函数值，得 $|S_X(a)-S_X(b)|\le B|a-b|$。故 $S_X$ 不仅凹，而且连续。

定义止损变换（又称正部积分或 call transform）

$$
C_X(t)=\mathbb E(X-t)_+,\qquad t\in\mathbb R.
$$

它非增、凸且 Lipschitz 常数至多一。对任意 $t$，逐点 $\sup_{0\le\theta\le1}\theta(X-t)=(X-t)_+$，并由 $\theta=\mathbf1_{\{X>t\}}$ 达到。按权重的期望 $\mathbb E\theta$ 分别取上确界，即

$$
C_X(t)=\sup_{0\le a\le1}(S_X(a)-ta),\qquad
S_X(a)=\inf_{t\in\mathbb R}(C_X(t)+ta).
$$

第一式由逐点最大化得到，第二式来自上章的阈值最优性。两式给出了上尾积分与止损变换的对偶关系。因此对有界变量 $X,Y$，

$$
S_X(a)\le S_Y(a)\ \text{对所有 }a
\quad\Longleftrightarrow\quad
C_X(t)\le C_Y(t)\ \text{对所有 }t.
$$

正向蕴含由两边减去 $ta$ 后取上确界得到，反向蕴含由两边加 $ta$ 后取下确界得到，不需要额外的分布连续性。

## 68.2 由止损变换刻画凸序

对两个有界实随机变量（可以定义在不同的概率空间上），若对每个实值凸函数 $\varphi:\mathbb R\to\mathbb R$（其在共同紧区间上的限制连续有界） 都有 $\mathbb E\varphi(X)\le\mathbb E\varphi(Y)$，则称 $X$ 在凸序下不超过 $Y$，记 $X\preceq_{\mathrm{cx}}Y$。由于仿射函数 $\varphi(x)=x$ 与 $\varphi(x)=-x$ 都凸，凸序要求二者均值相等。取 $\varphi(x)=(x-t)_+$ 又说明 $C_X(t)\le C_Y(t)$ 对所有 $t$ 成立。

反之，假设均值相同且上述止损比较成立。选择共同区间 $[-B,B]$（取 $B>0$），使两变量几乎处处取值于其中。在该区间每个连续凸函数可以由分段线性凸函数一致逼近：取一列最大间距趋于零的网格，使用连接相邻节点函数值的折线，因为凸性使相邻割线斜率非减，线性插值函数仍为凸函数；而原函数在该紧区间上的一致连续性保证线性插值一致收敛于原函数。对于这样的折线，在 $[-B,B]$ 上存在常数 $b,m_0$、内部折点 $t_j$ 与非负斜率增量 $\gamma_j$，使

$$
\varphi_{\rm pl}(x)=b+m_0x+\sum_{j=1}^k\gamma_j(x-t_j)_+.
$$

理由是在第一个区间设定初始斜率 $m_0$ 和截距，在每个随后折点增加非负的斜率差 $\gamma_j$，即可表示该分段线性函数。均值相等使仿射部分的期望相等，而止损比较使每个正部项的期望满足所需不等式。所以 $\mathbb E\varphi_{\rm pl}(X)\le\mathbb E\varphi_{\rm pl}(Y)$。由一致逼近取极限得到所有凸函数的期望比较。综上

$$
X\preceq_{\mathrm{cx}}Y
\quad\Longleftrightarrow\quad
\begin{cases}
\mathbb EX=\mathbb EY,\\
C_X(t)\le C_Y(t)\quad(t\in\mathbb R).
\end{cases}
$$

由于 68.1 的两个对偶公式，也等价于均值相同且 $S_X(a)\le S_Y(a)$ 对 $a\in[0,1]$ 成立。仅有正部函数的期望不等式不能推出均值相等：例如常量零与常量一满足所有正部比较，却不满足凸序所要求的相同均值。

## 68.3 条件期望、凸序与方差

考虑条件期望 $X=\mathbb E[Y\mid\mathcal G]$，其中 $\mathcal G$ 是子 $\sigma$ 代数，有界随机变量 $Y$ 的条件期望仍有界。由总期望公式 $\mathbb EX=\mathbb EY$；对任意 $t$，

$$
X-t\le\mathbb E[(Y-t)_+\mid\mathcal G],\qquad
0\le\mathbb E[(Y-t)_+\mid\mathcal G].
$$

两不等式合并得 $(X-t)_+\le\mathbb E[(Y-t)_+\mid\mathcal G]$，取期望即 $C_X(t)\le C_Y(t)$。所以 $X\preceq_{\mathrm{cx}}Y$，即条件期望使凸序不增。特别取 $\varphi(x)=x^2$，得到 $\operatorname{Var}(X)\le\operatorname{Var}(Y)$。此外，由 $\mathbb E[(Y-X)^2]=\mathbb E Y^2-\mathbb E X^2$（用 $\mathbb E(XY)=\mathbb E X^2$），相等当且仅当 $Y=X$ 几乎处处。

常量 $m$ 在凸序下不超过任意均值为 $m$ 的有界随机变量（取平凡 $\sigma$ 代数）。另一方面，任意 $A\le X\le B$ 且均值为 $m$ 的变量都在凸序下不超过某个仅取端点 $A,B$ 的变量 $Y$：设 $A<B$，$Y$ 取 $B$ 的概率为 $(m-A)/(B-A)$，取 $A$ 的概率为一减去上述概率。由凸函数图像不超过端点弦，有 $\varphi(X)\le (B-X)\varphi(A)/(B-A)+(X-A)\varphi(B)/(B-A)$，取期望得所需比较。若两端点重合，则此比较退化为同一常值分布的等号。

## 68.4 有限向量的主序

取有限均匀空间 $\{1,\ldots,n\}$，令 $X$ 的取值依次为 $x_1,\ldots,x_n$，$Y$ 的取值为 $y_1,\ldots,y_n$。将两组数值各自按降序排列，写 $x_{[1]}\ge\cdots\ge x_{[n]}$ 与 $y_{[1]}\ge\cdots\ge y_{[n]}$。对整数 $0\le k<n$ 及 $a\in[k/n,(k+1)/n]$，阈值最优性给出

$$
S_X(a)=\frac1n\sum_{j=1}^k x_{[j]}+(a-k/n)x_{[k+1]}.
$$

即先取权重一于前 $k$ 个原子，再在下一个原子上选取适当权重；若相邻值相同最优权重未必唯一但最优值不变。对 $Y$ 有对应表达式。因此两上尾积分在各相邻网格点之间为仿射函数，$S_X\le S_Y$ 对所有 $a$ 等价于在所有网格点检验该不等式。凸序判据变为

$$
\sum_{j=1}^k x_{[j]}\le\sum_{j=1}^k y_{[j]}
\quad(1\le k<n),\qquad
\sum_{j=1}^n x_j=\sum_{j=1}^n y_j.
$$

这就是有限向量的主序判据（此处称 $y$ 主序支配 $x$），并等价于对所有凸函数具有 $\sum_j\varphi(x_j)\le\sum_j\varphi(y_j)$。降序排列后各部分和的不等式刻画了所有凸函数的总和比较，仅比较最大值或方差不足以得到该判据。

## 68.5 习题

<div data-mb-exercise="ch68-ex01">

证明 $S_X$ 的凹性和 Lipschitz 连续性，并从点态最优选择导出 $C_X(t)=\sup_a(S_X(a)-ta)$。

</div>

<div data-mb-exercise="ch68-ex02">

令 $X$ 为 $[0,1]$ 上的均匀随机变量，求 $S_X(a)$ 和 $C_X(t)$ 的分段表达式，验证 $C_X(t)=\sup_a(S_X(a)-ta)$。

</div>

<div data-mb-exercise="ch68-ex03">

若两个有界实随机变量均值相同且 $C_X(t)\le C_Y(t)$ 对所有实数 $t$ 成立，利用凸折线逼近证明 $X\preceq_{\mathrm{cx}}Y$，并说明均值假设不可删除。

</div>

<div data-mb-exercise="ch68-ex04">

在有限均匀概率空间上，判定取值 $(3,2,1,0)$ 的 $X$ 与取值 $(4,1,1,0)$ 的 $Y$ 是否满足凸序。再分别计算二者的方差并比较所得结果。

</div>

<div data-mb-exercise="ch68-ex05">

证明任意有界 $Y$ 与 $X=\mathbb E[Y\mid\mathcal G]$ 满足 $X\preceq_{\mathrm{cx}}Y$，且方差相等当且仅当 $Y$ 存在 $\mathcal G$ 可测的版本。

</div>

[本章习题解答](SOLUTIONS.md#第六十八章)
