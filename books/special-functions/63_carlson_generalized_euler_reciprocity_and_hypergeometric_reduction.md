# 第六十三章　Carlson 广义 Euler 倒数变换与超几何约化

上一章引入 $F_{\boldsymbol\beta,q}$，它将正参数的 Carlson 积分表达为 Dirichlet 加权平均的负幂。现在通过另一类 Mellin 积分推导指数 $q$ 与 $B-q$ 之间的倒数变换，并在两个不同参数的情况下得到 Gauss 超几何函数表示。最后建立混合偏导之间的 Euler–Poisson–Darboux 型恒等式。它们使不同表面形式的特殊函数可以用同一条关系链相互校验。

## 63.1 Mellin–Beta 积分表示

设 $\beta_i>0,B=\sum_i\beta_i$，且 $x_i>0$。当 $0<q<B$ 时，对任意 $M>0$ 使用 Beta 积分，

$$
\int_0^\infty t^{B-q-1}(t+M)^{-B}\,dt
=M^{-q}\frac{\Gamma(B-q)\Gamma(q)}{\Gamma(B)}.
$$

证明只须令 $t=Mv$ 并在积分 $\int_0^\infty v^{B-q-1}(1+v)^{-B}dv$ 中进一步换元 $u=v/(1+v)$；指数条件保证两个端点均可积。代入上一章的 $M=\sum_iU_ix_i$ 和非负核恒等式，使用 Tonelli 定理得到

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)
=\frac{\Gamma(B)}{\Gamma(q)\Gamma(B-q)}
\int_0^\infty t^{B-q-1}\prod_i(t+x_i)^{-\beta_i}\,dt.
$$

取 $q=B-1$ 且 $B>1$ 时，积分中的 $t$ 次数为零，前置因子恰为 $B-1$，恢复原 Carlson 积分。对于 $q=0$ 或 $q=B$，这里的半轴积分前置形式并不直接适用；但 Dirichlet 期望定义在两个端点均有限，分别为 $F_{\boldsymbol\beta,0}=1$、$F_{\boldsymbol\beta,B}=\prod_i x_i^{-\beta_i}$。

## 63.2 倒数参数与互补指数

在上一节半轴积分中令 $t=1/s$。注意

$$
t^{B-q-1}dt=-s^{q-B-1}ds,\qquad
\prod_i(t+x_i)^{-\beta_i}
=s^B\left(\prod_i x_i^{-\beta_i}\right)
\prod_i(s+x_i^{-1})^{-\beta_i}.
$$

倒转积分上下限后组合，剩余的 $s$ 次数为 $q-1$，恰是互补指数 $B-q$ 的积分表示所需要的次数。Gamma 前置因子关于 $q$ 与 $B-q$ 对称。因此得到广义 Euler 倒数关系：

$$
\boxed{F_{\boldsymbol\beta,q}(\boldsymbol x)
=\left(\prod_i x_i^{-\beta_i}\right)
F_{\boldsymbol\beta,B-q}(\boldsymbol x^{-1}),}
$$

其中 $\boldsymbol x^{-1}$ 表示逐坐标取倒数。它已对 $0<q<B$ 证明；当 $q$ 趋两端点时，因 $M$ 在固定正紧区间内，Dirichlet 期望关于 $q$ 连续，故关系延伸到 $0\le q\le B$（本证明不需要超出该区间的推广）。

当 $q=B-1$ 时，这给出

$$
H_{\boldsymbol\beta}(\boldsymbol x)
=\left(\prod_i x_i^{-\beta_i}\right)F_{\boldsymbol\beta,1}(\boldsymbol x^{-1}).
$$

用第62章的均值下界和上界分别估计右边的 $F_{\boldsymbol\beta,1}$，得到另一组显式界：

$$
\frac{\prod_i x_i^{-\beta_i}}{\sum_i w_i/x_i}
\le H_{\boldsymbol\beta}(\boldsymbol x)
\le \left(\prod_i x_i^{-\beta_i}\right)\sum_i w_i x_i.
$$

其中 $w_i=\beta_i/B$。它可以与直接在指数 $B-1$ 上应用的均值界取交集，提升对 $H$ 的夹逼。

## 63.3 两组参数和 Gauss 超几何函数

若全部坐标参数只取两个不同正值 $a,b$，由合并性质，可只保留两个 Dirichlet 参数 $\alpha,\beta>0$，总形状 $B=\alpha+\beta$。第一权重 $U$ 服从 Beta$(\alpha,\beta)$，随机均值写成 $M=aU+b(1-U)=b(1-zU)$，其中 $z=1-a/b<1$。因此

$$
F_{(\alpha,\beta),q}(a,b)
=\frac{b^{-q}}{\mathrm B(\alpha,\beta)}
\int_0^1 u^{\alpha-1}(1-u)^{\beta-1}(1-zu)^{-q}\,du.
$$

这里 $\mathrm B$ 为 Beta 函数。右边正是 Gauss 超几何函数的 Euler 积分，故

$$
F_{(\alpha,\beta),q}(a,b)=b^{-q}{}_2F_1(q,\alpha;\alpha+\beta;1-a/b).
$$

为了核对级数系数，在 $|z|<1$ 内使用一致绝对收敛的二项级数并逐项积分，得到

$$
b^q F_{(\alpha,\beta),q}(a,b)
=\sum_{k=0}^\infty
\frac{(q)_k(\alpha)_k}{(\alpha+\beta)_k\,k!}z^k.
$$

$(q)_k$ 按升阶乘定义。对于任意 $a,b>0$，积分仍然收敛且没有分支歧义，给出实轴 $z<1$ 上的 Euler 积分表示；无需直接用超出收敛半径的幂级数。交换 $a,b$ 的角色，就可安排 $0\le z<1$。

例如 $\alpha=\beta=1,q=1$，$U$ 在 $[0,1]$ 均匀，若 $a\ne b$，直接积分得到

$$
F_{(1,1),1}(a,b)=\int_0^1\frac{du}{b+(a-b)u}
=\frac{\log a-\log b}{a-b},
$$

若 $a=b$，则连续极限为 $1/a$。这是 $H_{(1,1)}$ 的精确初等形式。

## 63.4 混合偏导的 Euler–Poisson–Darboux 关系

对 $0<q<B$ 的半轴表示，可以直接计算参数偏导。记 $G=\prod_k(t+x_k)^{-\beta_k}$，固定互异指标 $i,j$。当所有参数保持严格正，局部微分可由可积主控核交换。由于

$$
\frac{1}{t+x_j}-\frac{1}{t+x_i}
=\frac{x_i-x_j}{(t+x_i)(t+x_j)},
$$

将其乘 $\beta_i\beta_jG$ 后放回积分，即得到

$$
(x_i-x_j)\partial_i\partial_j F_{\boldsymbol\beta,q}
=\beta_j\partial_iF_{\boldsymbol\beta,q}
-\beta_i\partial_jF_{\boldsymbol\beta,q}.
$$

该式作为不含除法的恒等式在 $x_i=x_j$ 处仍成立，而此时右边为零。为了得到相等参数处真正的混合偏导值，可直接对 Dirichlet 期望微分：

$$
\partial_i\partial_jF_{\boldsymbol\beta,q}
=q(q+1)\mathbb E[U_iU_j M^{-q-2}].
$$

在所有 $x_k=a$ 时，代入上一章的交叉二阶矩，得到

$$
\partial_i\partial_jF_{\boldsymbol\beta,q}(a,\ldots,a)
=\frac{q(q+1)\beta_i\beta_j}{B(B+1)}a^{-q-2}\quad(i\ne j).
$$

这里必须区分在不同参数处可用商式求混合偏导，与重合参数处原恒等式只给出零等于零。这个关系可以用来核对前章已有的参数导数公式，并帮助在数值计算中避免相近参数的差商消去误差。

## 63.5 习题

<div data-mb-exercise="ch63-ex01">

从 Beta 积分和 Dirichlet 权重的核恒等式导出本章 Mellin–Beta 表示，明确指数条件 $0<q<B$。

</div>

<div data-mb-exercise="ch63-ex02">

用半轴积分中的倒数换元严格推导广义 Euler 关系，并说明如何得到两个端点的关系与 $H_{\boldsymbol\beta}$ 的互补均值界。

</div>

<div data-mb-exercise="ch63-ex03">

证明两个不同参数的 $F$ 化为 Gauss 超几何函数，并逐项积分给出 $|1-a/b|<1$ 的级数系数。说明超出级数半径时公式如何解释。

</div>

<div data-mb-exercise="ch63-ex04">

计算 $H_{(1,1)}(1,4)$，分别通过均匀权重积分及原半轴积分核对结果。证明当两个一般参数趋于相等时得到 $1/a$。

</div>

<div data-mb-exercise="ch63-ex05">

证明 Euler–Poisson–Darboux 混合偏导关系，并求所有参数同为 $a>0$ 时的混合偏导（$i\ne j$）。解释不能在重合参数处直接把前者改写成商式的原因。

</div>

[本章习题解答](SOLUTIONS.md#第六十三章)
