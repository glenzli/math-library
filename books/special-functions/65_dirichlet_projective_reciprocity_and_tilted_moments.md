# 第六十五章　Dirichlet 单纯形的射影变换与倾斜权重矩

第63章通过 Mellin–Beta 积分中的倒数换元，证明在 $0\le q\le B$ 时的互补指数关系。该限制来自半轴积分的可积范围，而随机加权均值的 Dirichlet 表示实际上对全部实数 $q$ 有效。本章直接对单纯形作射影换元，证明倒数关系在所有实指数下成立，并获得一个关于权重分布倾斜的更强结论。最后将这一方法应用到带权矩与参数微分。

## 65.1 射影变换及其 Jacobian

设 $r\ge2$，$a_i>0$，在开单纯形 $\{v_i>0,\sum_i v_i=1\}$ 上定义

$$
S(\boldsymbol v)=\sum_i a_i v_i,\qquad
u_i=\frac{a_i v_i}{S(\boldsymbol v)}.
$$

所有 $u_i$ 为正且和为一，因而该映射从开单纯形到自身。其逆由 $v_i=(u_i/a_i)/\sum_j(u_j/a_j)$ 给出，所以它是光滑双射。以下使用自由坐标 $v_1,\ldots,v_{r-1}$，其中 $v_r=1-\sum_{j<r}v_j$，因此 $\partial_j S=a_j-a_r$。对 $i,j<r$，

$$
\frac{\partial u_i}{\partial v_j}
=\frac{a_i}{S}\left[\delta_{ij}-\frac{v_i(a_j-a_r)}{S}\right].
$$

提取每行的 $a_i/S$，剩余矩阵为单位矩阵减秩一矩阵 $\boldsymbol v'\boldsymbol d^\top/S$，其中 $v'_i=v_i$、$d_j=a_j-a_r$。秩一行列式公式 $\det(I-xy^\top)=1-y^\top x$（可由多线性展开，因为两列以上取自秩一部分则相关）给出

$$
1-\frac{\sum_{j<r}v_j(a_j-a_r)}{S}=\frac{a_r}{S}.
$$

所以 Jacobian 的绝对值为

$$
\boxed{\left|\frac{\partial(u_1,\ldots,u_{r-1})}{\partial(v_1,\ldots,v_{r-1})}\right|=\frac{\prod_{i=1}^r a_i}{S^r}.}
$$

它严格正，且在闭单纯形上 $S$ 由 $\min_i a_i$ 和 $\max_i a_i$ 作正上下界，因此不会产生新的分母奇性。

## 65.2 Dirichlet 密度的精确变化

仍设 $\beta_i>0,B=\sum_i\beta_i$，Dirichlet 密度记为 $D_{\boldsymbol\beta}(\boldsymbol u)=C_{\boldsymbol\beta}\prod_i u_i^{\beta_i-1}$，其自由坐标体积元为 $du_1\cdots du_{r-1}$。代入 65.1 的变换及 Jacobian，注意 $\sum_i(\beta_i-1)=B-r$，得到

$$
D_{\boldsymbol\beta}(\boldsymbol u)d\boldsymbol u
=\left(\prod_i a_i^{\beta_i}\right)S(\boldsymbol v)^{-B}
D_{\boldsymbol\beta}(\boldsymbol v)d\boldsymbol v.
$$

取 $a_i=x_i^{-1}$，其中 $x_i>0$。此时 $S=\sum_i v_i/x_i$，而原加权均值 $M(\boldsymbol u)=\sum_i x_i u_i$ 化为

$$
M(\boldsymbol u)=\frac{\sum_i v_i}{S}=\frac1S.
$$

因而直接用变量换元可得任意实数 $q$ 下

$$
\begin{aligned}
F_{\boldsymbol\beta,q}(\boldsymbol x)
&=\int_\Delta M(\boldsymbol u)^{-q}D_{\boldsymbol\beta}(\boldsymbol u)d\boldsymbol u\\
&=\left(\prod_i x_i^{-\beta_i}\right)
\int_\Delta S(\boldsymbol v)^{q-B}D_{\boldsymbol\beta}(\boldsymbol v)d\boldsymbol v\\
&=\left(\prod_i x_i^{-\beta_i}\right)
F_{\boldsymbol\beta,B-q}(\boldsymbol x^{-1}).
\end{aligned}
$$

由于 $M,S$ 都有正的上下界，本换元没有给 $q$ 强加任何额外条件，证明了第63章互补指数关系对所有实数 $q$ 的推广。若 $r=1$，由 $U_1=1$ 直接验证同样恒等式。

## 65.3 一种精确的概率倾斜

上一节选择 $q=B$ 时，原密度乘以 $M^{-B}$，换元后恰好消去 $S^{-B}$，得到对任何有界可测函数 $h$，

$$
\mathbb E\left[M(\boldsymbol U)^{-B}
h\left(\frac{x_1 U_1}{M},\ldots,\frac{x_r U_r}{M}\right)\right]
=\left(\prod_i x_i^{-\beta_i}\right)\mathbb Eh(\boldsymbol U).
$$

右端的期望是原参数的 Dirichlet 分布。令 $h=1$ 恢复 $F_{\boldsymbol\beta,B}(\boldsymbol x)=\prod_i x_i^{-\beta_i}$。进一步定义倾斜概率 $d\mathbb P_x=M^{-B}d\mathbb P/(\prod_i x_i^{-\beta_i})$，则归一化重新加权后的变量

$$
V_i=\frac{x_iU_i}{M}
$$

在 $\mathbb P_x$ 下具有与原 $\boldsymbol U$ 完全相同的 Dirichlet 分布。这是完整的分布变换关系，而非仅仅一个积分恒等式。

例如令 $h(\boldsymbol v)=v_i$ 或 $v_iv_j$，由原 Dirichlet 矩得到

$$
\mathbb E_x\frac{x_iU_i}{M}=\frac{\beta_i}{B},\qquad
\mathbb E_x\frac{x_i x_j U_iU_j}{M^2}
=\frac{\beta_i\beta_j}{B(B+1)}\quad(i\ne j).
$$

当 $i=j$，右端改为 $\beta_i(\beta_i+1)/(B(B+1))$。这些关系说明参数改变后虽在原测度下随机凸组合的分布发生变化，但在适当负幂倾斜与射影重标定后，整个权重分布精确恢复到原始 Dirichlet 形式。

## 65.4 混合矩与参数导数统一式

对非负整数多重指标 $\boldsymbol k=(k_1,\ldots,k_r)$，$n=\sum_i k_i$，Dirichlet 密度乘 $\prod_iU_i^{k_i}$ 后，只是把原形状参数改为 $\boldsymbol\beta+\boldsymbol k$，相应常数为矩 $\mathbb E\prod_iU_i^{k_i}=\prod_i(\beta_i)_{k_i}/(B)_n$。因此对任意实 $q$，

$$
\mathbb E\left[M^{-q}\prod_iU_i^{k_i}\right]
=\frac{\prod_i(\beta_i)_{k_i}}{(B)_n}F_{\boldsymbol\beta+\boldsymbol k,q}(\boldsymbol x).
$$

在参数严格正的区域，$M$ 有统一正下界局部保持成立，故可逐次对 Dirichlet 期望中的 $x_i$ 求导；每次求导从负幂得到新的负幂和对应的 $U_i$，整理为

$$
\partial_{\boldsymbol x}^{\boldsymbol k}F_{\boldsymbol\beta,q}
=(-1)^n(q)_n
\frac{\prod_i(\beta_i)_{k_i}}{(B)_n}
F_{\boldsymbol\beta+\boldsymbol k,q+n}(\boldsymbol x).
$$

例如取 $q=B-1$，新的指数 $q+n=B+n-1$ 正好是新的形状总数减一，所以可以把右端再写为 $H_{\boldsymbol\beta+\boldsymbol k}$。而

$$
\frac{(B-1)_n}{(B)_n}=\frac{B-1}{B+n-1}
$$

使本式与第61章的 Carlson 混合导数公式一致。当 $q>0$，任意阶混合偏导符号交错；当 $q$ 为负整数，足够高阶的升阶乘为零，体现出此时函数本身是参数的有限次多项式。这个统一式不会把 $q$ 的限制与形状参数 $\boldsymbol\beta$ 的正性混淆。

## 65.5 习题

<div data-mb-exercise="ch65-ex01">

证明单纯形射影映射是光滑双射，并从自由坐标微分和秩一行列式公式推导其 Jacobian。

</div>

<div data-mb-exercise="ch65-ex02">

证明 Dirichlet 密度在射影变换下的乘性修正，并用 $a_i=1/x_i$ 将第63章的倒数关系推广到任意实数 $q$。

</div>

<div data-mb-exercise="ch65-ex03">

证明经过负 $B$ 次幂倾斜和变量 $V_i=x_iU_i/M$ 的射影重标定，权重恢复原 Dirichlet 分布。由此计算 $\mathbb E_x V_i^2$ 及 $\operatorname{Cov}_x(V_i,V_j)$。

</div>

<div data-mb-exercise="ch65-ex04">

通过乘权重单项式后比较 Dirichlet 归一化常数，推导一般的参数混合偏导公式，并核对 $q=B-1$ 时恢复第61章的 Carlson 导数公式。

</div>

<div data-mb-exercise="ch65-ex05">

设 $\beta=(1,1)$、$x=(2,5)$，取 $q=-1$（超出 $[0,B]$）。计算 $F_{\beta,-1}(2,5)$，再用直接一维积分核对倒数关系右端的值。

</div>

[本章习题解答](SOLUTIONS.md#第六十五章)
