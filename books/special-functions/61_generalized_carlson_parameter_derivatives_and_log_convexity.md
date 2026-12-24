# 第六十一章　广义 Carlson 积分的参数导数与联合对数凸性

Carlson 积分的参数变化不仅决定数值误差，也包含着积分之间的精确代数关系。上一章将三类对称积分统一为正指数向量定义的归一化函数，因此可以直接在一般指数形式下分析求导。下面推导任意混合阶参数导数的积分表示，证明公共平移的精确公式，并由概率加权解释参数的联合严格对数凸性。它们可用于判断参数依赖方向及给出可靠的插值和误差界。

## 61.1 任意阶参数微分

沿用 $H_{\boldsymbol\beta}$ 的定义，$\beta_i>0$、$x_i>0$、$B=\sum_i\beta_i>1$。令 $\boldsymbol\alpha=(\alpha_1,\ldots,\alpha_r)$ 是非负整数多重指标，$m=|\boldsymbol\alpha|=\sum_i\alpha_i$。在所有参数严格正的区域内，任意混合偏导都可在积分号下计算。理由是局部参数区间可取统一正下界 $\ell>0$，则任意已固定阶数的导数核绝对值被常数倍 $(t+\ell)^{-B-m}$ 控制，后者可积。

每次对 $x_i$ 微分使因子增加一个负幂，并乘相应的负指数。因此

$$
\partial^{\boldsymbol\alpha}_{\boldsymbol x}H_{\boldsymbol\beta}
=(-1)^m\frac{B-1}{B+m-1}
\left(\prod_i(\beta_i)_{\alpha_i}\right)H_{\boldsymbol\beta+\boldsymbol\alpha}(\boldsymbol x).
$$

归一化因子 $B-1$ 与 $B+m-1$ 的比值不能漏掉，因为改变指数后积分的前置因子发生变化。所有混合偏导的交错符号非负，且当 $m\ge1$ 时严格为正。这种性质可称为正多参数域上的完全单调性。特别地 $H$ 对每个参数分别严格递减，并且对每个参数分别凸。

对于 $R_F$，$\boldsymbol\beta=(1/2,1/2,1/2)$，对 $z$ 求一次导数后指数向量变成 $(1/2,1/2,3/2)$，前置系数是 $-(1/2)(1/2)/(3/2)=-1/6$，故得到过去使用过的 $\partial_z R_F=-R_D/6$。对于 $R_J(x,y,z,p)$ 的第四参数，求导则把指数 $1$ 变成 $2$，前置系数是 $-3/5$。这不是对任意别的有理因子简单照搬 $-1/6$ 的公式。

## 61.2 公共平移与 Euler 关系

记 $G(t;\boldsymbol x)=\prod_i(t+x_i)^{-\beta_i}$。由导数直接计算，

$$
\partial_t G(t;\boldsymbol x)=\sum_i\partial_{x_i}G(t;\boldsymbol x).
$$

因为参数严格正，$G(0;\boldsymbol x)=\prod_i x_i^{-\beta_i}$ 有限，且 $G(\infty;\boldsymbol x)=0$，故逐阶求导后积分得

$$
\sum_i\partial_{x_i}H_{\boldsymbol\beta}(\boldsymbol x)
=-(B-1)\prod_i x_i^{-\beta_i}.
$$

这是所有参数同时平移的微分公式：令 $g(c)=H_{\boldsymbol\beta}(\boldsymbol x+c\mathbf1)$，则 $g'(c)=-(B-1)\prod_i(x_i+c)^{-\beta_i}$ 在所有参数保持正的范围成立。积分该式便给出公共平移前后的差值，无需计算每个参数的独立导数。

由齐次性 $H_{\boldsymbol\beta}(a\boldsymbol x)=a^{1-B}H_{\boldsymbol\beta}(\boldsymbol x)$，在 $a=1$ 对 $a$ 求导，得到 Euler 恒等式

$$
\sum_i x_i\partial_{x_i}H_{\boldsymbol\beta}
=(1-B)H_{\boldsymbol\beta}.
$$

将任意一阶导数公式代入，可将上述两类关系写成加权参数积分等式。对第一类 Carlson 积分，特别得到公共平移导数 $-\tfrac12(xyz)^{-1/2}$。这里不能把公共平移的公式未经检验延到有零参数的边界上，因为其右侧可能发散。

## 61.3 概率加权与对数 Hessian

对严格正参数 $\boldsymbol x$，令

$$
Z(\boldsymbol x)=\int_0^\infty G(t;\boldsymbol x)\,dt>0,\qquad
d\mu_{\boldsymbol x}(t)=\frac{G(t;\boldsymbol x)}{Z(\boldsymbol x)}\,dt,
$$

则 $\mu_{\boldsymbol x}$ 是 $[0,\infty)$ 上的概率测度。记 $q_i(t)=1/(t+x_i)$，用 $\mathbb E$ 表示在该测度下的期望。由于 $H_{\boldsymbol\beta}=(B-1)Z$，由一阶参数微分式，

$$
\partial_{x_i}\log H_{\boldsymbol\beta}=-\beta_i\mathbb E q_i.
$$

二阶求导时，既要考虑概率权重随参数变化的作用，也要考虑 $q_i$ 本身随参数变化。对不同的 $i,j$，积分核的混合二阶导数为 $\beta_i\beta_j q_iq_j G$；当 $i=j$，则系数为 $\beta_i(\beta_i+1)q_i^2G$。由 $\partial_{ij}\log H=H_{ij}/H-H_iH_j/H^2$，于是统一得到

$$
\partial_{ij}\log H_{\boldsymbol\beta}
=\mathbf1_{i=j}\beta_i\mathbb E q_i^2
+\beta_i\beta_j\operatorname{Cov}(q_i,q_j).
$$

其中协方差是在同一个概率测度下计算。因而对任意实向量 $v$，

$$
v^\top\nabla^2\log H_{\boldsymbol\beta}v
=\sum_i\beta_i v_i^2\mathbb E q_i^2
+\operatorname{Var}\!\left(\sum_i\beta_i v_iq_i\right)>0
\quad(v\ne0).
$$

理由是方差非负，而第一项对非零 $v$ 严格正，因为所有 $\beta_i>0$ 且 $q_i>0$。由此得到联合严格对数凸性：对不同的两个正参数向量 $\boldsymbol x,\boldsymbol y$ 及 $0<\theta<1$，

$$
H_{\boldsymbol\beta}((1-\theta)\boldsymbol x+\theta\boldsymbol y)
<H_{\boldsymbol\beta}(\boldsymbol x)^{1-\theta}
 H_{\boldsymbol\beta}(\boldsymbol y)^\theta.
$$

这比单独每个变量的凸性更强，并且严格性不要求两个参数向量逐坐标成比例或具有某种顺序关系。

此外，$q_i,q_j$ 都是同一标量变量 $t$ 的递减函数，故其协方差非负。可用独立同分布的 $T,T'$ 写

$$
2\operatorname{Cov}(q_i,q_j)
=\mathbb E[(q_i(T)-q_i(T'))(q_j(T)-q_j(T'))]\ge0.
$$

所以对数 Hessian 不仅正定，其全部非对角元素也非负。这是特定积分核结构提供的额外信息，不是一般联合对数凸函数必然具备的条件。

## 61.4 对数支撑平面与参数变化

严格对数凸性给出一阶凸函数的支撑平面下界：对于正参数 $\boldsymbol x,\boldsymbol y$，

$$
\log H_{\boldsymbol\beta}(\boldsymbol y)\ge
\log H_{\boldsymbol\beta}(\boldsymbol x)
-\sum_i\beta_i\mathbb E_{\mu_{\boldsymbol x}}q_i\,(y_i-x_i).
$$

这可以通过沿参数线段积分单调的方向导数得到。取指数后，是一个以导数期望构成的正下界。若采用等参数 $\boldsymbol x=(a,\ldots,a)$，则

$$
\mathbb E_{\mu_{\boldsymbol x}}q_i
=\frac{\int_0^\infty(t+a)^{-B-1}\,dt}{\int_0^\infty(t+a)^{-B}\,dt}
=\frac{B-1}{Ba}.
$$

所以对任意正 $\boldsymbol y$，

$$
H_{\boldsymbol\beta}(\boldsymbol y)\ge
a^{1-B}
\exp\left(-\frac{B-1}{Ba}\sum_i\beta_i(y_i-a)\right).
$$

若选 $a=\sum_i\beta_i y_i/B$，指数项恰为一，得到加权均值下界 $H_{\boldsymbol\beta}(\boldsymbol y)\ge a^{1-B}$，与上一章的加权算术几何平均考虑相一致。除了这个特别的中心外，支撑平面公式还允许从任意已知参数点出发，得到另一个局部可检查的比较下界。

## 61.5 习题

<div data-mb-exercise="ch61-ex01">

从归一化积分证明任意混合阶偏导的公式，解释归一化比例 $(B-1)/(B+m-1)$，并计算 $R_F$ 对 $z$ 的二阶导数的积分表示。

</div>

<div data-mb-exercise="ch61-ex02">

证明公共平移公式和齐次性的 Euler 关系，并在等参数 $\boldsymbol x=(a,\ldots,a)$ 时用直接积分核对二者。

</div>

<div data-mb-exercise="ch61-ex03">

重新推导对数 Hessian 的协方差表达式及其严格正定性，并证明所有非对角元素非负。

</div>

<div data-mb-exercise="ch61-ex04">

设两个正参数向量 $\boldsymbol x,\boldsymbol y$ 不同，证明沿它们连接的参数线段有严格对数凸性，并由支撑平面导出以加权算术平均为中心的全局下界。

</div>

<div data-mb-exercise="ch61-ex05">

令 $x_1=\cdots=x_r=a>0$。计算 $\partial_i\log H$ 与 $\partial_{ij}\log H$（包括 $i=j$），将结果写成只含 $\beta_i,B,a$ 的表达式，并核对 Hessian 沿全一向量的二次型。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
